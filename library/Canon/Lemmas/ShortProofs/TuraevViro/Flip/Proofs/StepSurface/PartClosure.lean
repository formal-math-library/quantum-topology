/-
The closure of a surface complex with a modelled part replaced.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Flip.Proofs.StepSurface.ModelPart
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.ReplacedClosure

/-!
# The closure with a modelled part replaced

Two models with the same rim, placed in two surface complexes which agree outside them, give the
closure by discs of the second surface from that of the first, with the same sides.

## Main definitions

* `IsModelSwap`: two models with the same rim and nothing else in common.

## Main results

* `exists_partSwap`: the swap of the parts.
* `exists_partClosure`: the closure.
-/

open PreAbstractSimplicialComplex TuraevViro TuraevViro.Surfaces TuraevViro.Excision Function

noncomputable section

namespace ShortProofs.TuraevViroExtended

/-- The models `(F, L)` and `(F', L')`, the places of the second among those of the first by `π`,
have the same free darts and share only simplices on one of them. -/
structure IsModelSwap {m m' : ℕ} (F : Finset (Finset (Fin m))) (L : List (Fin m × Fin m × Fin m))
    (F' : Finset (Finset (Fin m'))) (L' : List (Fin m' × Fin m' × Fin m'))
    (π : Fin m' → Fin m) : Prop where
  rim_left : ∀ i j : Fin m, i ≠ j → {i, j} ∈ F → (∀ k, (i, j, k) ∉ L) →
    ∃ i' j' : Fin m', i' ≠ j' ∧ {i', j'} ∈ F' ∧ (∀ k, (i', j', k) ∉ L') ∧ π i' = i ∧ π j' = j
  rim_right : ∀ i' j' : Fin m', i' ≠ j' → {i', j'} ∈ F' → (∀ k, (i', j', k) ∉ L') →
    π i' ≠ π j' ∧ {π i', π j'} ∈ F ∧ ∀ k, (π i', π j', k) ∉ L
  seam : ∀ s ∈ F, ∀ s' ∈ F', s = s'.image π →
    ∃ i j : Fin m, i ≠ j ∧ {i, j} ∈ F ∧ (∀ k, (i, j, k) ∉ L) ∧ s ⊆ {i, j}

variable {n n' m m' : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
  {K' : PreAbstractSimplicialComplex (Fin n')} {P : Set (Fin 3 → Fin n)}
  {P' : Set (Fin 3 → Fin n')} {F : Finset (Finset (Fin m))}
  {L : List (Fin m × Fin m × Fin m)} {F' : Finset (Finset (Fin m'))}
  {L' : List (Fin m' × Fin m' × Fin m')} {π : Fin m' → Fin m}

/-- **The swap of a modelled part.**  The second surface is numbered by `φ` as the first; the
models sit in them by `ε ∘ σ` and `ε' ∘ σ'`, positive and with their other sets of places no
simplices; what is outside them is common, with the same positive triangles. -/
theorem exists_partSwap
    (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P')
    (hM : IsPartModel F L) (hM' : IsPartModel F' L') (hswap : IsModelSwap F L F' L' π)
    {σ : Equiv.Perm (Fin m)} {σ' : Equiv.Perm (Fin m')} {ε : Fin m → Fin n} {ε' : Fin m' → Fin n'}
    {τ : Fin m' → Fin m} {φ : Fin n' → Fin n} (hε : StrictMono ε) (hε' : StrictMono ε')
    (hτ : StrictMono τ) (hφ : StrictMono φ) (hcomm : ∀ i, φ (ε' i) = ε (τ i))
    (hπ : ∀ i, τ (σ' i) = σ (π i)) (hrange : ∀ k, ε k ∈ Set.range φ → k ∈ Set.range τ)
    (hsingle : ∀ x, {x} ∈ K.faces) (hsingle' : ∀ x, {x} ∈ K'.faces)
    (hpos : ∀ p ∈ L, ![ε (σ p.1), ε (σ p.2.1), ε (σ p.2.2)] ∈ P)
    (hout : ∀ w, w.Nonempty → w ∉ F → w.image (ε ∘ σ) ∉ K.faces)
    (hpos' : ∀ p ∈ L', ![ε' (σ' p.1), ε' (σ' p.2.1), ε' (σ' p.2.2)] ∈ P')
    (hout' : ∀ w, w.Nonempty → w ∉ F' → w.image (ε' ∘ σ') ∉ K'.faces)
    (hold : ∀ s ∈ K.faces, (∀ t ∈ K'.faces, t.image φ ≠ s) → ∃ u : Finset (Fin m), u.image ε = s)
    (hnew : ∀ t ∈ K'.faces, t.image φ ∉ K.faces → ∃ u : Finset (Fin m'), u.image ε' = t)
    (hkept : ∀ x y z, ({φ x, φ y, φ z} : Finset (Fin n)) ∈ K.faces →
      (∀ u : Finset (Fin m), u.image ε ≠ {φ x, φ y, φ z}) →
      (![φ x, φ y, φ z] ∈ P ↔ ![x, y, z] ∈ P')) :
    ∃ (LW : PreAbstractSimplicialComplex (Fin m)) (M : PreAbstractSimplicialComplex (Fin n))
      (KS : PreAbstractSimplicialComplex (Fin m)) (PS : Set (Fin 3 → Fin m))
      (KS' : PreAbstractSimplicialComplex (Fin m')) (PS' : Set (Fin 3 → Fin m')),
      IsPartSwap KS PS KS' PS' K P K' P' LW M ε ε' id τ id φ ε := by
  classical
  obtain ⟨hto, hback, hcoh, hfree⟩ := hM.part hε.injective hP hpos hout
  obtain ⟨hto', hback', hcoh', hfree'⟩ := hM'.part hε'.injective hP' hpos' hout'
  let KS := modelComplex hM σ
  let KS' := modelComplex hM' σ'
  let LW : PreAbstractSimplicialComplex (Fin m) :=
    { faces := KS.faces ∪ (Finset.image τ '' KS'.faces)
      isRelLowerSet_faces := KS.isRelLowerSet_faces.union fun s hs => by
        obtain ⟨u, hu, rfl⟩ := hs
        refine ⟨(KS'.isRelLowerSet_faces hu).1.image τ, fun w hw hne => ?_⟩
        obtain ⟨w', hw', rfl⟩ := Finset.subset_image_iff.1 hw
        exact ⟨w', (KS'.isRelLowerSet_faces hu).2 hw' (Finset.image_nonempty.1 hne), rfl⟩ }
  let M : PreAbstractSimplicialComplex (Fin n) :=
    { faces := K.faces ∪ (Finset.image φ '' K'.faces)
      isRelLowerSet_faces := K.isRelLowerSet_faces.union fun s hs => by
        obtain ⟨u, hu, rfl⟩ := hs
        refine ⟨(K'.isRelLowerSet_faces hu).1.image φ, fun w hw hne => ?_⟩
        obtain ⟨w', hw', rfl⟩ := Finset.subset_image_iff.1 hw
        exact ⟨w', (K'.isRelLowerSet_faces hu).2 hw' (Finset.image_nonempty.1 hne), rfl⟩ }
  have hτε : ∀ u : Finset (Fin m'), (u.image τ).image ε = (u.image ε').image φ := fun u => by
    rw [Finset.image_image, Finset.image_image]
    exact Finset.image_congr fun i _ => (hcomm i).symm
  have hLW : ∀ i : Fin m, {i} ∈ LW.faces := fun i =>
    Or.inl (hback _ (by simpa using hsingle (ε i)))
  have hMf : ∀ u ∈ LW.faces, u.image ε ∈ M.faces := fun u hu => by
    rcases hu with hu | ⟨u', hu', rfl⟩
    exacts [Or.inl (hto u hu), Or.inr ⟨_, hto' u' hu', (hτε u').symm⟩]
  have hleft : IsPushout KS K LW M ε id id ε :=
    { strictMono_left := hε
      strictMono_right := strictMono_id
      strictMono_inl := strictMono_id
      strictMono_inr := hε
      image_left_mem := hto
      image_right_mem := fun s hs => Or.inl (by rwa [Finset.image_id])
      comp_eq := fun _ => rfl
      faces_iff := fun s => by
        refine ⟨fun hs => ?_, ?_⟩
        · by_cases hsK : s ∈ K.faces
          · exact Or.inl ⟨s, hsK, Finset.image_id⟩
          · obtain ⟨t, ht, rfl⟩ := hs.resolve_left hsK
            obtain ⟨u, rfl⟩ := hnew t ht hsK
            exact Or.inr ⟨_, Or.inr ⟨u, hback' u ht, rfl⟩, hτε u⟩
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          exacts [Or.inl (by rwa [Finset.image_id]), hMf t ht]
      common := fun t ht t' _ he => by
        rw [Finset.image_id] at he
        exact ⟨t', hback t' (he ▸ ht), he.symm⟩
      singleton_mem_left := hsingle
      singleton_mem_right := hLW
      singleton_mem := fun x => Or.inl (hsingle x) }
  have hright : IsPushout KS' K' LW M ε' τ φ ε :=
    { strictMono_left := hε'
      strictMono_right := hτ
      strictMono_inl := hφ
      strictMono_inr := hε
      image_left_mem := hto'
      image_right_mem := fun s hs => Or.inr ⟨s, hs, rfl⟩
      comp_eq := hcomm
      faces_iff := fun s => by
        refine ⟨fun hs => ?_, ?_⟩
        · by_cases hsK : ∃ t ∈ K'.faces, t.image φ = s
          · exact Or.inl hsK
          · rcases hs with hs | ⟨t, ht, rfl⟩
            · obtain ⟨u, rfl⟩ := hold s hs fun t ht e => hsK ⟨t, ht, e⟩
              exact Or.inr ⟨u, Or.inl (hback u hs), rfl⟩
            · exact absurd ⟨t, ht, rfl⟩ hsK
        · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
          exacts [Or.inr ⟨t, ht, rfl⟩, hMf t ht]
      common := fun t ht t' _ he => by
        obtain ⟨u, rfl⟩ : ∃ u : Finset (Fin m'), u.image τ = t' := by
          refine ⟨Finset.univ.filter fun i => τ i ∈ t', Finset.ext fun k => ?_⟩
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hk => ?_⟩
          obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (he ▸ Finset.mem_image_of_mem ε hk)
          obtain ⟨i, rfl⟩ := hrange k ⟨z, hz⟩
          exact ⟨i, hk, rfl⟩
        rw [hτε] at he
        have he' := Finset.image_injective hφ.injective he
        exact ⟨u, hback' u (he' ▸ ht), he'.symm⟩
      singleton_mem_left := hsingle'
      singleton_mem_right := hLW
      singleton_mem := fun x => Or.inl (hsingle x) }
  have hdart : ∀ {i j : Fin m}, i ≠ j → {i, j} ∈ F → (∀ k, (i, j, k) ∉ L) →
      ∃ d : KS.Dart, IsFree {t | ε ∘ t ∈ P} d ∧ d.1 = (σ i, σ j) := fun {i j} hij hF hL => by
    refine ⟨⟨(σ i, σ j), σ.injective.ne hij, ?_⟩, (hfree _).2 (by simpa using hL), rfl⟩
    show ({σ i, σ j} : Finset (Fin m)).image σ.symm ∈ F
    simpa using hF
  refine ⟨LW, M, KS, {t | ε ∘ t ∈ P}, KS', {t | ε' ∘ t ∈ P'}, ?_⟩
  exact
    { left := hleft
      right := hright
      order_left := hP
      order_right := hP'
      part_left := hcoh
      part_right := hcoh'
      map_left := fun x y z h => by rwa [Set.mem_ofPred_eq, comp_vecThree] at h
      map_right := fun x y z h => by rwa [Set.mem_ofPred_eq, comp_vecThree] at h
      outside := fun x y z x' y' z' hx hy hz hf hnot => by
        obtain rfl : x = φ x' := hx
        obtain rfl : y = φ y' := hy
        obtain rfl : z = φ z' := hz
        exact hkept x' y' z' hf fun u hu => hnot u (hback u (hu ▸ hf)) hu
      rim_left := fun d hd => by
        have hdF : ({σ.symm d.1.1, σ.symm d.1.2} : Finset (Fin m)) ∈ F := by
          have : ({d.1.1, d.1.2} : Finset (Fin m)).image σ.symm ∈ F := d.2.2
          simpa using this
        obtain ⟨i, j, hij, hF, hL, hi, hj⟩ :=
          hswap.rim_left _ _ (σ.symm.injective.ne d.2.1) hdF ((hfree d).1 hd)
        refine ⟨⟨(σ' i, σ' j), σ'.injective.ne hij, ?_⟩, (hfree' _).2 (by simpa using hL), ?_, ?_⟩
        · show ({σ' i, σ' j} : Finset (Fin m')).image σ'.symm ∈ F'
          simpa using hF
        · show τ (σ' i) = d.1.1
          rw [hπ, hi, σ.apply_symm_apply]
        · show τ (σ' j) = d.1.2
          rw [hπ, hj, σ.apply_symm_apply]
      rim_right := fun d hd => by
        have hdF : ({σ'.symm d.1.1, σ'.symm d.1.2} : Finset (Fin m')) ∈ F' := by
          have : ({d.1.1, d.1.2} : Finset (Fin m')).image σ'.symm ∈ F' := d.2.2
          simpa using this
        obtain ⟨hij, hF, hL⟩ :=
          hswap.rim_right _ _ (σ'.symm.injective.ne d.2.1) hdF ((hfree' d).1 hd)
        obtain ⟨e, he, he'⟩ := hdart hij hF hL
        refine ⟨e, he, (congrArg Prod.fst he').trans ?_, (congrArg Prod.snd he').trans ?_⟩
        all_goals simp only [← hπ, σ'.apply_symm_apply]
      seam := fun s hs s' hs' he => by
        rw [Finset.image_id] at he
        subst he
        have hπ' : σ.symm ∘ τ = π ∘ σ'.symm := funext fun i => by
          show σ.symm (τ i) = π (σ'.symm i)
          rw [Equiv.symm_apply_eq, ← hπ, σ'.apply_symm_apply]
        obtain ⟨i, j, hij, hF, hL, hsub⟩ := hswap.seam _ hs _ hs' (by
          rw [Finset.image_image, Finset.image_image, hπ'])
        obtain ⟨e, he, he'⟩ := hdart hij hF hL
        refine ⟨e, he, fun w hw => ?_⟩
        simpa [he', Equiv.symm_apply_eq] using hsub (Finset.mem_image_of_mem σ.symm hw) }

/-- **The closure with a modelled part replaced.**  The second surface is numbered by `φ` as the
first; the models sit in them by `ε ∘ σ` and `ε' ∘ σ'`, positive and with their other sets of
places no simplices; what is outside them is common, with the same positive triangles. -/
theorem exists_partClosure {ι : Type} {v : ι → Fin n} {v' : ι → Fin n'}
    (hP : IsTriangleOrder K P) (hP' : IsTriangleOrder K' P') (S : DiscClosure K P v)
    (hM : IsPartModel F L) (hM' : IsPartModel F' L') (hswap : IsModelSwap F L F' L' π)
    {σ : Equiv.Perm (Fin m)} {σ' : Equiv.Perm (Fin m')} {ε : Fin m → Fin n} {ε' : Fin m' → Fin n'}
    {τ : Fin m' → Fin m} {φ : Fin n' → Fin n} (hε : StrictMono ε) (hε' : StrictMono ε')
    (hτ : StrictMono τ) (hφ : StrictMono φ) (hcomm : ∀ i, φ (ε' i) = ε (τ i))
    (hπ : ∀ i, τ (σ' i) = σ (π i)) (hrange : ∀ k, ε k ∈ Set.range φ → k ∈ Set.range τ)
    (hsingle : ∀ x, {x} ∈ K.faces) (hsingle' : ∀ x, {x} ∈ K'.faces)
    (hv : ∀ j, φ (v' j) = v j)
    (hpos : ∀ p ∈ L, ![ε (σ p.1), ε (σ p.2.1), ε (σ p.2.2)] ∈ P)
    (hout : ∀ w, w.Nonempty → w ∉ F → w.image (ε ∘ σ) ∉ K.faces)
    (hpos' : ∀ p ∈ L', ![ε' (σ' p.1), ε' (σ' p.2.1), ε' (σ' p.2.2)] ∈ P')
    (hout' : ∀ w, w.Nonempty → w ∉ F' → w.image (ε' ∘ σ') ∉ K'.faces)
    (hold : ∀ s ∈ K.faces, (∀ t ∈ K'.faces, t.image φ ≠ s) → ∃ u : Finset (Fin m), u.image ε = s)
    (hnew : ∀ t ∈ K'.faces, t.image φ ∉ K.faces → ∃ u : Finset (Fin m'), u.image ε' = t)
    (hkept : ∀ x y z, ({φ x, φ y, φ z} : Finset (Fin n)) ∈ K.faces →
      (∀ u : Finset (Fin m), u.image ε ≠ {φ x, φ y, φ z}) →
      (![φ x, φ y, φ z] ∈ P ↔ ![x, y, z] ∈ P')) :
    ∃ S' : DiscClosure K' P' v', ∀ j,
      (StringNet.walk S.toMap (S.base.1 (Sum.inr j))).map (fun x => (x.1.1, x.1.2)) =
        (StringNet.walk S'.toMap (S'.base.1 (Sum.inr j))).map fun x => (φ x.1.1, φ x.1.2) := by
  obtain ⟨_, _, _, _, _, _, h⟩ := exists_partSwap hP hP' hM hM' hswap hε hε' hτ hφ hcomm hπ hrange
    hsingle hsingle' hpos hout hpos' hout' hold hnew hkept
  exact h.exists_discClosure S v' hv

end ShortProofs.TuraevViroExtended
