/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SimplicialComplex.CollaredCompletion
import Canon.Lemmas.SimplicialComplex.CollaredManifold.EdgeLinks

/-!
# The collared complex of a manifold with boundary

Let `K` be a three-manifold pair with boundary the image of a surface `L` under `ι`.  Then `K`
with the cone cylinder over `L` below it is again such a pair, with boundary the bottom, and an
orientation of `K` extends to it in one way.  With a cone over the bottom it is a singular
manifold.

## Main results

* `PreAbstractSimplicialComplex.isManifoldPair_collared`
* `PreAbstractSimplicialComplex.isOrientation_collared`
* `PreAbstractSimplicialComplex.eq_of_isOrientation_collared`
* `PreAbstractSimplicialComplex.coneOff_eq_coneCompletion`
* `PreAbstractSimplicialComplex.isSingularManifold_collaredCompletion`
* `PreAbstractSimplicialComplex.isOrientation_collaredCompletion`
-/

open Finset Function

namespace PreAbstractSimplicialComplex

open CollarVertex

variable {U V : Type*} [DecidableEq U] [DecidableEq V]
  {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex U} {ι : U → V}

/-! ### The collared manifold -/

section Manifold

variable (hι : Injective ι) (h : IsManifoldPair K (L.map ι))
include hι h

/-- Every simplex of the collared complex lies in a tetrahedron. -/
theorem exists_tetrahedron_collared {t : Finset (CollarVertex U V)}
    (ht : t ∈ (collared L K (singleton : V → Finset V) ι).faces) :
    ∃ f ∈ (collared L K (singleton : V → Finset V) ι).faces, t ⊆ f ∧ f.card = 4 := by
  by_cases hoff : ∃ x ∈ t, ∀ v, x ≠ top v
  · obtain ⟨s, k, a, b, c, hT, hsub⟩ := exists_collarCell hι h ht hoff
    exact ⟨_, collarCell_mem hι h hT s k, hsub, by
      rw [card_image_of_injective _ (collarCell_injective hι hT s k), card_univ, Fintype.card_fin]⟩
  · push Not at hoff
    obtain ⟨a, rfl⟩ : ∃ a : Finset V, t = a.image top := ⟨topPart t, Finset.ext fun x =>
      ⟨fun hx => by obtain ⟨v, rfl⟩ := hoff x hx; simpa using hx, fun hx => by
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
        simpa using hv⟩⟩
    obtain ⟨f, hf, hsub, h4⟩ := h.exists_tetrahedron a (mem_of_image_top_mem ht)
    exact ⟨f.image top, image_top_mem_collared hf, image_subset_image hsub,
      by rw [card_image_of_injective _ top_injective, h4]⟩

/-- The collared complex is finite. -/
theorem finite_collared : (collared L K (singleton : V → Finset V) ι).faces.Finite := by
  have hK : {v : V | ({v} : Finset V) ∈ K.faces}.Finite :=
    h.finite.preimage Finset.singleton_injective.injOn
  have hL := finite_boundary hι h
  have hV : {x : CollarVertex U V |
      ({x} : Finset (CollarVertex U V)) ∈ (collared L K (singleton : V → Finset V) ι).faces}.Finite
      := by
    refine (((hK.image top).union ((hL.preimage Finset.singleton_injective.injOn).image
      (bottom (V := V)))).union
      ((hL.preimage Subtype.val_injective.injOn).image centre)).subset ?_
    rintro (v | u | σ) hx
    · refine Or.inl (Or.inl ⟨v, ?_, rfl⟩)
      exact mem_of_image_top_mem (L := L) (ι := ι) (by simpa using hx)
    · refine Or.inl (Or.inr ⟨u, ?_, rfl⟩)
      rcases eq_image_of_forall_not_centre hx (by simp) with ⟨a, -, e⟩ | ⟨σ, hσ, e⟩
      · simpa using (e ▸ mem_singleton_self _ : bottom u ∈ a.image (top (U := U)))
      · obtain rfl : ({u} : Finset U) = σ := Finset.image_injective (bottom_injective (V := V))
          (by simpa using e)
        exact hσ
    · refine Or.inr ⟨σ, ?_, rfl⟩
      exact ((mem_collared_iff_of_centre hι h (mem_singleton_self _)).1 hx).1 σ
        (mem_singleton_self _)
  refine hV.toFinset.powerset.finite_toSet.subset fun t ht => ?_
  exact mem_powerset.2 fun x hx => hV.mem_toFinset.2
    (mem_faces_of_subset ht (singleton_subset_iff.2 hx) (singleton_nonempty x))

/-- The collared complex is a manifold pair with the bottom as its boundary. -/
theorem isManifoldPair_collared :
    IsManifoldPair (collared L K (singleton : V → Finset V) ι) (L.map bottom) where
  finite := finite_collared hι h
  card_le t ht := by
    obtain ⟨f, -, hsub, h4⟩ := exists_tetrahedron_collared hι h ht
    exact h4 ▸ card_le_card hsub
  le := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact image_bottom_mem_collared hσ
  exists_tetrahedron t ht := exists_tetrahedron_collared hι h ht
  apex := by
    rintro _ ⟨σ, hσ, rfl⟩ h3
    rw [card_image_of_injective _ bottom_injective] at h3
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    exact ⟨_, apex_bottom hι h ⟨hab, hac, hbc, hσ⟩⟩
  two_apexes t ht h3 hB := by
    obtain ⟨v, w, i, hv, hw, hvf, hwf, hoff, hne, rfl, huniq, -⟩ :=
      hasOpposite_of_mem hι h ht h3 hB
    refine ⟨v i, w i, hne, fun x => ⟨fun hx => huniq x hx.1 hx.2, ?_⟩⟩
    rintro (rfl | rfl)
    · exact ⟨notMem_erase _ _, by rwa [insert_erase (mem_image_of_mem v (mem_univ i))]⟩
    · have e := erase_image_eq hv hw 1 i fun j hj => (hoff j hj).symm
      rw [show v ((1 : Equiv.Perm (Fin 4)) i) = v i from rfl] at e
      rw [← e]
      exact ⟨notMem_erase _ _, by rwa [insert_erase (mem_image_of_mem w (mem_univ i))]⟩
  card_le_three := by
    rintro _ ⟨σ, hσ, rfl⟩
    exact card_image_le.trans (boundary_card_le hι h hσ)
  isCircle_link := by
    rintro x ⟨σ, hσ, hσx : σ.image bottom = {x}⟩
    obtain ⟨u, hu⟩ := (L.isRelLowerSet_faces hσ).1
    obtain rfl : bottom u = x := mem_singleton.1 (hσx ▸ mem_image_of_mem bottom hu)
    classical
    let g : V → CollarVertex U V := fun v => if hv : ∃ u, ι u = v then bottom hv.choose else top v
    have hg : Injective g := fun v v' e => by
      simp only [g] at e
      split_ifs at e with h₁ h₂
      · exact h₁.choose_spec.symm.trans ((congrArg ι (bottom.inj e)).trans h₂.choose_spec)
      · exact top.inj e
    have hgι : g ∘ ι = bottom := funext fun u => by
      have hex : ∃ u', ι u' = ι u := ⟨u, rfl⟩
      simp [g, hι hex.choose_spec]
    have hv : ({ι u} : Finset V) ∈ (L.map ι).faces :=
      mem_faces_map.2 ⟨{u}, mem_faces_of_subset hσ (singleton_subset_iff.2 hu)
        (singleton_nonempty u), image_singleton ι u⟩
    have := (h.isCircle_link (ι u) hv).map hg
    rwa [← link_map (L.map ι) hg, image_singleton, map_map, hgι,
      show g (ι u) = bottom u from congrFun hgι u] at this
  connected_link e he h2 a b ha hb := connected_link_collared hι h he h2 ha hb

variable {P : Set (Fin 4 → V)} (hP : K.IsOrientation P)
include hP

/-- The sign rule of the collared orderings under a permutation. -/
theorem comp_perm_mem_collaredOrderings {v : Fin 4 → CollarVertex U V} (hv : Injective v)
    (hvf : univ.image v ∈ (collared L K (singleton : V → Finset V) ι).faces)
    (π : Equiv.Perm (Fin 4)) :
    v ∘ π ∈ collaredOrderings L ι P ↔
      (v ∈ collaredOrderings L ι P ↔ Equiv.Perm.sign π = 1) := by
  by_cases hoff : ∃ x ∈ univ.image v, ∀ u, x ≠ top u
  · obtain ⟨s, k, a, b, c, hT, hsub⟩ := exists_collarCell hι h hvf hoff
    have himg : univ.image v = univ.image (collarCell ι s k a b c) :=
      eq_of_subset_of_card_le hsub (by
        rw [card_image_of_injective _ (collarCell_injective hι hT s k),
          card_image_of_injective _ hv])
    obtain ⟨τ, rfl⟩ := exists_perm_comp_eq hv himg.symm
    rw [comp_assoc, show ⇑τ ∘ ⇑π = ⇑(τ * π) from rfl, collarCell_comp_mem_iff hι h hP hT,
      collarCell_comp_mem_iff hι h hP hT, Equiv.Perm.sign_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h2 | h2 <;>
      simp [h1, h2]
  · push Not at hoff
    obtain ⟨v', rfl⟩ : ∃ v' : Fin 4 → V, v = top ∘ v' :=
      ⟨fun i => (hoff (v i) (mem_image_of_mem v (mem_univ i))).choose,
        funext fun i => (hoff (v i) (mem_image_of_mem v (mem_univ i))).choose_spec⟩
    rw [← image_image] at hvf
    rw [comp_assoc, top_comp_mem_iff, top_comp_mem_iff]
    exact hP.2.1 v' hv.of_comp (mem_of_image_top_mem hvf) π

/-- An orientation of a manifold with boundary extends to the collared complex. -/
theorem isOrientation_collared :
    (collared L K (singleton : V → Finset V) ι).IsOrientation (collaredOrderings L ι P) := by
  have hM := isManifoldPair_collared hι h
  refine ⟨?_, fun v hv hvf π => comp_perm_mem_collaredOrderings hι h hP hv hvf π,
    fun v w hv hvf hw hwf h0 hoff => ?_, hM.finite, hM.card_le⟩
  · rintro _ (⟨v, hv, rfl⟩ | hw)
    · refine ⟨top_injective.comp (hP.1 v hv).1, ?_⟩
      rw [← image_image]
      exact image_top_mem_collared (hP.1 v hv).2
    · obtain ⟨s, k, a, b, c, π, hT, -, rfl⟩ := (mem_collarOrderings_iff hι h hP).1 hw
      exact ⟨(collarCell_injective hι hT s k).comp π.injective,
        by rw [image_comp_perm]; exact collarCell_mem hι h hT s k⟩
  have ev : (univ.image w).erase (w 0) = (univ.image v).erase (v 0) :=
    erase_image_eq hv hw 1 0 fun j hj => (hoff j hj).symm
  have hvm := mem_image_of_mem v (mem_univ 0)
  have hwm := mem_image_of_mem w (mem_univ 0)
  have h3 : ((univ.image v).erase (v 0)).card = 3 := by
    rw [card_erase_of_mem hvm, card_image_of_injective _ hv, card_univ, Fintype.card_fin]
  have htf := mem_faces_of_subset hvf (erase_subset (v 0) _)
    (show ((univ.image v).erase (v 0)).Nonempty from card_pos.1 (by omega))
  have hA : v 0 ∉ (univ.image v).erase (v 0) ∧ insert (v 0) ((univ.image v).erase (v 0)) ∈
      (collared L K (singleton : V → Finset V) ι).faces :=
    ⟨notMem_erase _ _, by rwa [insert_erase hvm]⟩
  have hB : w 0 ∉ (univ.image v).erase (v 0) ∧ insert (w 0) ((univ.image v).erase (v 0)) ∈
      (collared L K (singleton : V → Finset V) ι).faces := by
    rw [← ev]
    exact ⟨notMem_erase _ _, by rwa [insert_erase hwm]⟩
  by_cases hbot : (univ.image v).erase (v 0) ∈ (L.map (bottom (V := V))).faces
  · obtain ⟨x, hx⟩ := hM.apex _ hbot h3
    exact absurd (((hx _).1 hA).trans ((hx _).1 hB).symm) h0
  obtain ⟨p, q, i, hp, hq, hpf, hqf, hpq, hne, e, huniq, hsign⟩ :=
    hasOpposite_of_mem hι h htf h3 hbot
  have main : ∀ {v w p q : Fin 4 → CollarVertex U V}, Injective v → Injective p → Injective q →
      univ.image p ∈ (collared L K (singleton : V → Finset V) ι).faces →
      univ.image q ∈ (collared L K (singleton : V → Finset V) ι).faces →
      (∀ j, j ≠ 0 → v j = w j) → (∀ j, j ≠ i → p j = q j) →
      (univ.image v).erase (v 0) = (univ.image p).erase (p i) → v 0 = p i → w 0 = q i →
      (p ∈ collaredOrderings L ι P ↔ q ∉ collaredOrderings L ι P) →
      (v ∈ collaredOrderings L ι P ↔ w ∉ collaredOrderings L ι P) := by
    intro v w p q hv hp hq hpf hqf hoff hpq e ev ew hsign
    have himg : univ.image p = univ.image v := by
      rw [← insert_erase (mem_image_of_mem p (mem_univ i)), ← e, ← ev,
        insert_erase (mem_image_of_mem v (mem_univ 0))]
    obtain ⟨π, hπ⟩ := exists_perm_comp_eq hv himg
    have hi : π 0 = i := hp ((congrFun hπ 0).symm.trans ev)
    subst hπ
    obtain rfl : w = q ∘ π := funext fun j => by
      rcases eq_or_ne j 0 with rfl | hj
      · simp [hi, ew]
      · rw [← hoff j hj]
        exact hpq _ fun e' => hj (π.injective (e'.trans hi.symm))
    rw [comp_perm_mem_collaredOrderings hι h hP hp hpf,
      comp_perm_mem_collaredOrderings hι h hP hq hqf]
    by_cases hq' : q ∈ collaredOrderings L ι P <;> simp [hsign, hq']
  rcases huniq _ hA.1 hA.2 with h1 | h1 <;> rcases huniq _ hB.1 hB.2 with h2 | h2
  · exact absurd (h1.trans h2.symm) h0
  · exact main hv hp hq hpf hqf hoff hpq e h1 h2 (hsign P hP)
  · have hsign' : q ∈ collaredOrderings L ι P ↔ p ∉ collaredOrderings L ι P := by
      rw [hsign P hP, not_not]
    have e' : (univ.image v).erase (v 0) = (univ.image q).erase (q i) :=
      e.trans (erase_image_eq hp hq 1 i fun j hj => (hpq j hj).symm).symm
    exact main hv hq hp hqf hpf hoff (fun j hj => (hpq j hj).symm) e' h1 h2 hsign'
  · exact absurd (h1.trans h2.symm) h0

/-- An orientation of the collared complex is determined by its part at the top. -/
theorem eq_of_isOrientation_collared {Q : Set (Fin 4 → CollarVertex U V)}
    (hQ : (collared L K (singleton : V → Finset V) ι).IsOrientation Q)
    (htop : ∀ v : Fin 4 → V, Injective v → univ.image v ∈ K.faces → (top ∘ v ∈ Q ↔ v ∈ P)) :
    Q = collaredOrderings L ι P := by
  have hO := isOrientation_collared hι h hP
  have step : ∀ {v w : Fin 4 → CollarVertex U V}, Injective v →
      univ.image v ∈ (collared L K (singleton : V → Finset V) ι).faces → Injective w →
      univ.image w ∈ (collared L K (singleton : V → Finset V) ι).faces → ∀ i : Fin 4,
      (∀ j, j ≠ i → v j = w j) → v i ≠ w i →
      (v ∈ Q ↔ v ∈ collaredOrderings L ι P) → (w ∈ Q ↔ w ∈ collaredOrderings L ι P) :=
    fun {v w} hv hvf hw hwf i hoff hne hag => by
      classical
      have h1 := hQ.mem_iff_notMem_of_eq_off hv hvf hw hwf i hne hoff
      have h2 := hO.mem_iff_notMem_of_eq_off hv hvf hw hwf i hne hoff
      exact not_iff_not.1 (h1.symm.trans (hag.trans h2))
  have cell : ∀ {a b c : U} (s : Bool) (k : Fin 3), IsTriple L a b c →
      (collarCell ι s k a b c ∈ Q ↔ collarCell ι s k a b c ∈ collaredOrderings L ι P) := by
    intro a b c s k ht
    have hc := fun s k => collarCell_injective hι ht s k
    have hm := fun s k => collarCell_mem hι h ht s k
    obtain ⟨d, hd⟩ := exists_apex hι h ht
    obtain ⟨hd₁, hd₂⟩ := (hd d).2 rfl
    obtain ⟨hinj, himg⟩ := injective_and_image_apex hι ht hd₁
    have t0 := step (top_injective.comp hinj) (by
        rw [← image_image, himg]; exact image_top_mem_collared hd₂) (hc true 0) (hm true 0) 3
      (fun j hj => by fin_cases j <;> simp_all [collarCell, sideVertex])
      (by simp [collarCell, centre₃]) (by
        rw [htop _ hinj (by rwa [himg]), top_comp_mem_iff])
    have h01 : ∀ s, collarCell ι s 0 a b c 2 ≠ collarCell ι s 1 a b c 2 := fun s => by
      cases s <;> simp [collarCell, sideVertex, centre₂]
    have h12 : ∀ s, collarCell ι s 1 a b c 1 ≠ collarCell ι s 2 a b c 1 := fun s => by
      cases s <;> simp [collarCell, sideVertex, centre₁]
    have t1 := step (hc true 0) (hm true 0) (hc true 1) (hm true 1) 2
      (fun j hj => by fin_cases j <;> simp_all [collarCell]) (h01 true) t0
    have t2 := step (hc true 1) (hm true 1) (hc true 2) (hm true 2) 1
      (fun j hj => by fin_cases j <;> simp_all [collarCell]) (h12 true) t1
    have f2 := step (hc true 2) (hm true 2) (hc false 2) (hm false 2) 0
      (fun j hj => by fin_cases j <;> simp_all [collarCell])
      (by simp [collarCell, sideVertex]) t2
    have f1 := step (hc false 2) (hm false 2) (hc false 1) (hm false 1) 1
      (fun j hj => by fin_cases j <;> simp_all [collarCell]) (h12 false).symm f2
    have f0 := step (hc false 1) (hm false 1) (hc false 0) (hm false 0) 2
      (fun j hj => by fin_cases j <;> simp_all [collarCell]) (h01 false).symm f1
    match s, k with
    | true, 0 => exact t0
    | true, 1 => exact t1
    | true, 2 => exact t2
    | false, 0 => exact f0
    | false, 1 => exact f1
    | false, 2 => exact f2
  refine Set.ext fun v => ?_
  by_cases hv : Injective v ∧ univ.image v ∈ (collared L K (singleton : V → Finset V) ι).faces
  swap
  · exact iff_of_false (fun hm => hv (hQ.1 v hm)) (fun hm => hv (hO.1 v hm))
  obtain ⟨hv, hvf⟩ := hv
  by_cases hoff : ∃ x ∈ univ.image v, ∀ u, x ≠ top u
  · obtain ⟨s, k, a, b, c, hT, hsub⟩ := exists_collarCell hι h hvf hoff
    have himg : univ.image v = univ.image (collarCell ι s k a b c) :=
      eq_of_subset_of_card_le hsub (by
        rw [card_image_of_injective _ (collarCell_injective hι hT s k),
          card_image_of_injective _ hv])
    obtain ⟨τ, rfl⟩ := exists_perm_comp_eq hv himg.symm
    rw [hQ.2.1 _ (collarCell_injective hι hT s k) (collarCell_mem hι h hT s k) τ,
      hO.2.1 _ (collarCell_injective hι hT s k) (collarCell_mem hι h hT s k) τ, cell s k hT]
  · push Not at hoff
    obtain ⟨v', rfl⟩ : ∃ v' : Fin 4 → V, v = top ∘ v' :=
      ⟨fun i => (hoff (v i) (mem_image_of_mem v (mem_univ i))).choose,
        funext fun i => (hoff (v i) (mem_image_of_mem v (mem_univ i))).choose_spec⟩
    rw [← image_image] at hvf
    rw [htop v' hv.of_comp (mem_of_image_top_mem hvf), top_comp_mem_iff]

end Manifold

/-! ### The cone over the bottom -/

section Cone

omit [DecidableEq U] in
/-- A complex with a cone over the image of a complex in it, as a cone completion. -/
theorem coneOff_eq_coneCompletion {A : PreAbstractSimplicialComplex V} {j : U → V}
    (hne : L.faces.Nonempty) :
    coneOff A L j = coneCompletion (A.map ((↑) : V → WithTop V))
      (L.map fun u => (j u : WithTop V)) ⊤ := by
  refine SetLike.ext fun t => ?_
  change (t.Nonempty ∧ _) ↔ _ ∨ _
  constructor
  · rintro ⟨hnet, hs | ⟨s, hs, hts⟩⟩
    · exact Or.inl hs
    refine Or.inr ⟨hnet, ?_⟩
    rcases (t.erase ⊤).eq_empty_or_nonempty with he | he
    · refine Or.inr ⟨?_, ?_⟩
      · exact ((erase_eq_empty_iff t ⊤).1 he).resolve_left hnet.ne_empty
      · exact hne.imp' (fun u => u.image fun u => (j u : WithTop V)) fun u hu => ⟨u, hu, rfl⟩
    · have hsub : t.erase ⊤ ⊆ s.image fun u => (j u : WithTop V) := fun x hx => by
        obtain ⟨hx1, hx2⟩ := mem_erase.1 hx
        exact (mem_insert.1 (hts hx2)).resolve_left hx1
      rcases hs with rfl | hs
      · simp at hsub
        simp [hsub] at he
      · exact Or.inl (mem_faces_of_subset (mem_faces_map.2 ⟨s, hs, rfl⟩) hsub he)
  · rintro (⟨s, hs, rfl⟩ | ⟨hnet, ⟨s, hs, e⟩ | ⟨rfl, -⟩⟩)
    · exact ⟨(A.isRelLowerSet_faces hs).1.image _, Or.inl ⟨s, hs, rfl⟩⟩
    · refine ⟨hnet, Or.inr ⟨s, Or.inr hs, fun x hx => ?_⟩⟩
      rcases eq_or_ne x ⊤ with rfl | hx'
      · exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        rw [show s.image (fun u => (j u : WithTop V)) = t.erase ⊤ from e]
        exact mem_erase.2 ⟨hx', hx⟩
    · exact ⟨singleton_nonempty _, Or.inr ⟨∅, Or.inl rfl, by simp⟩⟩

omit [DecidableEq U] in
/-- Over any complex the cone adds at most its apex to the cone completion. -/
theorem mem_coneOff_iff {A : PreAbstractSimplicialComplex V} {j : U → V}
    {t : Finset (WithTop V)} :
    t ∈ (coneOff A L j).faces ↔ t ∈ (coneCompletion (A.map ((↑) : V → WithTop V))
      (L.map fun u => (j u : WithTop V)) ⊤).faces ∨ t = {⊤} := by
  rcases L.faces.eq_empty_or_nonempty with hL | hL
  · refine ⟨?_, ?_⟩
    · rintro ⟨hne, hs | ⟨s, hs, hts⟩⟩
      · exact Or.inl (Or.inl hs)
      · obtain rfl : s = ∅ := hs.resolve_right fun hs => by simp [hL] at hs
        simp only [image_empty, insert_empty_eq] at hts
        exact Or.inr ((subset_singleton_iff.1 hts).resolve_left hne.ne_empty)
    · rintro ((⟨s, hs, rfl⟩ | ⟨-, ⟨s, hs, -⟩ | ⟨-, _, ⟨s, hs, -⟩⟩⟩) | rfl)
      · exact ⟨(A.isRelLowerSet_faces hs).1.image _, Or.inl ⟨s, hs, rfl⟩⟩
      · simp [hL] at hs
      · simp [hL] at hs
      · exact ⟨singleton_nonempty _, Or.inr ⟨∅, Or.inl rfl, by simp⟩⟩
  · rw [coneOff_eq_coneCompletion hL]
    refine ⟨Or.inl, fun ht => ht.elim id ?_⟩
    rintro rfl
    exact Or.inr ⟨singleton_nonempty _, Or.inr
      ⟨rfl, hL.elim fun σ hσ => ⟨_, mem_faces_map.2 ⟨σ, hσ, rfl⟩⟩⟩⟩

variable (hι : Injective ι) (h : IsManifoldPair K (L.map ι))
include hι h

omit hι h in
theorem singleton_top_notMem_map {A : PreAbstractSimplicialComplex V} :
    ({⊤} : Finset (WithTop V)) ∉ (A.map ((↑) : V → WithTop V)).faces := by
  intro hm
  obtain ⟨σ, -, e⟩ := mem_faces_map.1 hm
  obtain ⟨x, -, hx⟩ := mem_image.1
    (e ▸ mem_singleton_self _ : (⊤ : WithTop V) ∈ σ.image ((↑) : V → WithTop V))
  exact WithTop.coe_ne_top hx

/-- The collared complex and its bottom with a further last vertex are a manifold pair. -/
theorem isManifoldPair_collared_coe :
    IsManifoldPair
      ((collared L K (singleton : V → Finset V) ι).map
        ((↑) : CollarVertex U V → WithTop (CollarVertex U V)))
      (L.map fun u => ((bottom u : CollarVertex U V) : WithTop (CollarVertex U V))) := by
  have := (isManifoldPair_collared hι h).map
    (WithTop.coe_injective (α := CollarVertex U V))
  rwa [map_map] at this

/-- The collared complex with the cone over its bottom is a singular manifold. -/
theorem isSingularManifold_collaredCompletion :
    (collaredCompletion L K (singleton : V → Finset V) ι).IsSingularManifold := by
  unfold collaredCompletion
  have hM := (isManifoldPair_collared_coe hι h).isSingularManifold_coneCompletion
    singleton_top_notMem_map
  obtain ⟨hfin, hcard, hedge, htri⟩ := hM
  have hmem : ∀ {t}, 1 < t.card →
      (t ∈ (coneOff (collared L K (singleton : V → Finset V) ι) L bottom).faces ↔ _) :=
    fun {t} ht => mem_coneOff_iff.trans (or_iff_left (by rintro rfl; simp at ht))
  have hlink : ∀ {s : Finset (WithTop (CollarVertex U V))}, 1 < s.card →
      (coneOff (collared L K (singleton : V → Finset V) ι) L bottom).link s =
        (coneCompletion ((collared L K (singleton : V → Finset V) ι).map (↑))
          (L.map fun u => ((bottom u : CollarVertex U V) : WithTop (CollarVertex U V))) ⊤).link s :=
    fun hs => SetLike.ext fun t => and_congr_right fun _ => and_congr_right fun _ =>
      hmem (hs.trans_le (card_le_card subset_union_right))
  refine ⟨(hfin.union (Set.finite_singleton {⊤})).subset fun t ht => mem_coneOff_iff.1 ht,
    fun t ht => ?_, fun s hs h2 => ?_, fun s hs h3 => ?_⟩
  · rcases mem_coneOff_iff.1 ht with ht | rfl
    · exact hcard t ht
    · simp
  · rw [hlink (by omega)]
    exact hedge s ((hmem (by omega)).1 hs) h2
  · rw [hlink (by omega)]
    exact htri s ((hmem (by omega)).1 hs) h3

/-- An orientation of the manifold extends to the collared complex with the cone. -/
theorem isOrientation_collaredCompletion {P : Set (Fin 4 → V)} (hP : K.IsOrientation P) :
    (collaredCompletion L K (singleton : V → Finset V) ι).IsOrientation
      (coneOrientation ((collared L K (singleton : V → Finset V) ι).map (↑))
        (L.map fun u => ((bottom u : CollarVertex U V) : WithTop (CollarVertex U V))) ⊤
        ((((↑) : CollarVertex U V → WithTop (CollarVertex U V)) ∘ ·) ''
          collaredOrderings L ι P)) := by
  unfold collaredCompletion
  have hM := isManifoldPair_collared_coe hι h
  obtain ⟨hfin, hcard, -, -⟩ :
      (coneOff (collared L K (singleton : V → Finset V) ι) L bottom).IsSingularManifold :=
    isSingularManifold_collaredCompletion hι h
  obtain ⟨h1, h2, h3, -, -⟩ := hM.isOrientation_coneOrientation singleton_top_notMem_map
    ((isOrientation_collared hι h hP).map WithTop.coe_injective)
  have key : ∀ {v : Fin 4 → WithTop (CollarVertex U V)}, Injective v →
      univ.image v ∈ (coneOff (collared L K (singleton : V → Finset V) ι) L bottom).faces →
      univ.image v ∈ (coneCompletion ((collared L K (singleton : V → Finset V) ι).map (↑))
        (L.map fun u => ((bottom u : CollarVertex U V) : WithTop (CollarVertex U V))) ⊤).faces :=
    fun {v} hv hvf => (mem_coneOff_iff.1 hvf).resolve_right fun e => by
      have e' := congrArg Finset.card e
      rw [card_image_of_injective _ hv] at e'
      simp at e'
  exact ⟨fun v hv => ⟨(h1 v hv).1, mem_coneOff_iff.2 (Or.inl (h1 v hv).2)⟩,
    fun v hv hvf => h2 v hv (key hv hvf),
    fun v w hv hvf hw hwf => h3 v w hv (key hv hvf) hw (key hw hwf), hfin, hcard⟩

end Cone

end PreAbstractSimplicialComplex
