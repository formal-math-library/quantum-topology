import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldDegree.Pieces
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantPull
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonSurface
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonTurn
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Degrees on chains of ribbons

Two fields joined on the strips of some ribbon cycles without zeros, along segments at their ends,
and by segments without zeros on a further set have the same degree on every chain of the strips
and of simplices in that set, read in space, whose boundary lies where the fields agree.

## Main results

* `Canon.SmoothTriangulation.RibbonCycle.exists_stripPiece`;
* `Canon.SmoothTriangulation.RibbonCycle.sphereDegree_eq_of_strips`.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.SmoothTriangulation.RibbonCycle

open FieldDegree

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [Nonempty M]
  {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}
  {C : Finset (Fin T.numVertices)} {δ : ℝ} {f : (EuclideanSpace ℝ (Fin 3)) → M}
      {Z : Set (EuclideanSpace ℝ (Fin 3))}
  {X₁ X₂ : ∀ q : M, TangentSpace (𝓡 3) q}

/-- The prism over the loop once round the circle, in the circle by the height. -/
def circlePrism : singularChains (AddCircle (1 : ℝ) × ℝ) 2 :=
  prismChain (AddCircle (1 : ℝ)) 1 1
    (pushChain ⟨fun t : I => ((t : ℝ) : AddCircle (1 : ℝ)),
      continuous_quotient_mk'.comp continuous_subtype_val⟩ 1
        (pathSimplex (ContinuousMap.id I)).toChain)

/-- The prism is bounded at the two ends of the height. -/
theorem singularBoundary_circlePrism :
    singularBoundary (AddCircle (1 : ℝ) × ℝ) 1 circlePrism ∈
      chainsWithin {q : AddCircle (1 : ℝ) × ℝ | q.2 = 0 ∨ q.2 = 1} 1 := by
  have h0 : singularBoundary (AddCircle (1 : ℝ)) 0
      (pushChain ⟨fun t : I => ((t : ℝ) : AddCircle (1 : ℝ)),
        continuous_quotient_mk'.comp continuous_subtype_val⟩ 1
          (pathSimplex (ContinuousMap.id I)).toChain) = 0 := by
    rw [← pushChain_singularBoundary, singularBoundary_pathSimplex, map_sub, pushChain_toChain,
      pushChain_toChain, sub_eq_zero]
    refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun _ => ?_)
    show (((1 : I) : ℝ) : AddCircle (1 : ℝ)) = (((0 : I) : ℝ) : AddCircle (1 : ℝ))
    rw [Icc.coe_one, Icc.coe_zero, AddCircle.coe_period]
    rfl
  rw [circlePrism, singularBoundary_prismChain, h0, map_zero, sub_zero]
  exact sub_mem
    (pushChain_mem (B := {q : AddCircle (1 : ℝ) × ℝ | q.2 = 0 ∨ q.2 = 1})
      ((ContinuousMap.id (AddCircle (1 : ℝ))).prodMk (ContinuousMap.const _ (1 : ℝ)))
      (fun _ => Or.inr rfl) _)
    (pushChain_mem (B := {q : AddCircle (1 : ℝ) × ℝ | q.2 = 0 ∨ q.2 = 1})
      ((ContinuousMap.id (AddCircle (1 : ℝ))).prodMk (ContinuousMap.const _ (0 : ℝ)))
      (fun _ => Or.inl rfl) _)

variable (R : RibbonCycle F C δ) {a c : ℝ}

/-- A homotopy without zeros on a strip, along segments at its ends, read in space through an
injective local diffeomorphism, is one on the prism over the circle mapped to the strip. -/
theorem exists_stripPiece (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x) (hZ : IsOpen Z)
    (hinj : InjOn f Z) (ha : a ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hac : a ≤ c)
    {ρ : C(I × ℝ, (EuclideanSpace ℝ (Fin 3)))} (hρZ : ∀ p, ρ p ∈ Z)
        (hρ : ∀ p, f (ρ p) = R.strip ha hc p)
    {H : ∀ (_ : ℝ) (l t : ℝ), TangentSpace (𝓡 3) (R.loop l t)}
    (hH : ContinuousOn (fun z : ℝ × ℝ × ℝ => (⟨R.loop z.2.1 z.2.2, H z.1 z.2.1 z.2.2⟩ :
      TangentBundle (𝓡 3) M)) (Icc 0 1 ×ˢ (Icc a c ×ˢ univ)))
    (hper : ∀ s l t, H s l (t + 1) = H s l t)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc a c, ∀ t, H s l t ≠ 0)
    (h01 : ∀ l ∈ Icc a c, ∀ t, H 0 l t = X₁ (R.loop l t) ∧ H 1 l t = X₂ (R.loop l t))
    (hend : ∀ l, l = a ∨ l = c → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
      H s l t = (1 - s) • X₁ (R.loop l t) + s • X₂ (R.loop l t)) :
    ∃ (π : C(AddCircle (1 : ℝ) × ℝ, (EuclideanSpace ℝ (Fin 3))))
        (G : C((AddCircle (1 : ℝ) × ℝ) × ℝ, (EuclideanSpace ℝ (Fin 3)))),
      pushChain π 2 circlePrism =
          pushChain ρ 2 (prismChain I 1 1 (pathSimplex (ContinuousMap.id I)).toChain) ∧
      (∀ q, ∃ p, p.2 = q.2 ∧ ρ p = π q) ∧ (∀ q, G q ≠ 0) ∧
      (∀ q, G (q, 0) = pullVector f X₁ (π q)) ∧ (∀ q, G (q, 1) = pullVector f X₂ (π q)) ∧
      (∀ q, q.2 = 0 ∨ q.2 = 1 → ∀ s, G (q, s) =
        (1 - (projIcc 0 1 zero_le_one s : ℝ)) • pullVector f X₁ (π q) +
          (projIcc 0 1 zero_le_one s : ℝ) • pullVector f X₂ (π q)) := by
  obtain ⟨e, he⟩ := exists_homeomorph_image_of_isLocalDiffeomorphAt hf hZ hinj
  have hd : ∀ s : ℝ, stripDistance a c s ∈ Icc a c := fun s =>
    uIcc_of_le hac ▸ stripDistance_mem_uIcc a c s
  have hρper : ∀ (t : ℝ) (s : ℝ), R.loop (stripDistance a c s) t ∈ f '' Z := fun t s => by
    refine ⟨ρ (⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, s), hρZ _, ?_⟩
    rw [hρ, strip_apply]
    have hp : Periodic (R.loop (stripDistance a c s)) 1 := fun t =>
      congrArg T'.extend (R.curve_periodic _ t)
    simpa [Int.self_sub_floor] using hp.sub_int_mul_eq ⌊t⌋ (x := t)
  -- the strip over the circle
  have hquot : IsOpenQuotientMap
      (Prod.map (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (id : ℝ → ℝ)) (id : ℝ → ℝ)) :=
    (QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).prodMap
      IsOpenQuotientMap.id
  have hquot' : IsOpenQuotientMap (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) (id : ℝ → ℝ)) :=
    QuotientAddGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id
  let γ : ℝ × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun p => e.symm
      ⟨R.loop (stripDistance a c p.2) p.1, hρper p.1 p.2⟩
  have hfγ : ∀ p : ℝ × ℝ, f (γ p) = R.loop (stripDistance a c p.2) p.1 := fun p =>
    (he _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
  have hγZ : ∀ p, γ p ∈ Z := fun p => (e.symm _).2
  have hloop : Continuous fun p : ℝ × ℝ => R.loop (stripDistance a c p.2) p.1 :=
    R.continuous_loop_uncurry ((continuous_stripDistance a c).comp continuous_snd)
      (fun p => Icc_subset_Icc ha.1 hc.2 (hd p.2)) continuous_fst
  have hγ : Continuous γ :=
    continuous_subtype_val.comp (e.symm.continuous.comp (hloop.subtype_mk _))
  have hγper : ∀ (t s : ℝ), γ (t + 1, s) = γ (t, s) := fun t s =>
    hinj (hγZ _) (hγZ _) (by
      rw [hfγ, hfγ]
      exact congrArg T'.extend (R.curve_periodic _ t))
  let V : (ℝ × ℝ) × ℝ → (EuclideanSpace ℝ (Fin 3)) := fun p =>
    (differential (𝓡 3) (𝓡 3) f (γ p.1)).inverse
      (H (projIcc 0 1 zero_le_one p.2) (stripDistance a c p.1.2) p.1.1)
  have hV : Continuous V := continuous_iff_continuousAt.2 fun p =>
    continuousAt_inverse_differential (W := fun p : (ℝ × ℝ) × ℝ =>
        (⟨R.loop (stripDistance a c p.1.2) p.1.1,
          H (projIcc 0 1 zero_le_one p.2) (stripDistance a c p.1.2) p.1.1⟩ :
            TangentBundle (𝓡 3) M))
      (hγ.comp continuous_fst).continuousAt
      ((hH.comp_continuous (((continuous_subtype_val.comp
          ((continuous_projIcc (h := zero_le_one' ℝ)).comp continuous_snd))).prodMk
        (((continuous_stripDistance a c).comp (continuous_snd.comp continuous_fst)).prodMk
          (continuous_fst.comp continuous_fst)))
        fun p => ⟨(projIcc 0 1 zero_le_one p.2).2, hd _, trivial⟩).continuousAt)
      (fun p => (hfγ p.1).symm) (hf _ (hγZ _))
  have hVper : ∀ (t s u : ℝ), V ((t + 1, s), u) = V ((t, s), u) := fun t s u => by
    simp only [V, hγper]
    exact congrArg _ (hper _ _ t)
  have hγl : ∀ s, Periodic (fun t => γ (t, s)) 1 := fun s t => hγper t s
  have hVl : ∀ s u, Periodic (fun t => V ((t, s), u)) 1 := fun s u t => hVper t s u
  let π : C(AddCircle (1 : ℝ) × ℝ, (EuclideanSpace ℝ (Fin 3))) := ⟨fun q => (hγl q.2).lift q.1,
    hquot'.isQuotientMap.continuous_iff.2 hγ⟩
  let G : C((AddCircle (1 : ℝ) × ℝ) × ℝ, (EuclideanSpace ℝ (Fin 3))) :=
      ⟨fun q => (hVl q.1.2 q.2).lift q.1.1,
    hquot.isQuotientMap.continuous_iff.2 hV⟩
  have hπ : ∀ (t s : ℝ), π ((t : AddCircle (1 : ℝ)), s) = γ (t, s) := fun _ _ => rfl
  have hG : ∀ (t s u : ℝ), G (((t : AddCircle (1 : ℝ)), s), u) = V ((t, s), u) := fun _ _ _ => rfl
  have hread : ∀ (t s : ℝ) (X : ∀ q : M, TangentSpace (𝓡 3) q) (v : (EuclideanSpace ℝ (Fin 3))),
      v = X (R.loop (stripDistance a c s) t) →
        (differential (𝓡 3) (𝓡 3) f (γ (t, s))).inverse v = pullVector f X (γ (t, s)) := by
    intro t s X v hv
    rw [pullVector, hfγ, hv]
  refine ⟨π, G, ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q => ?_, fun q hq u => ?_⟩
  · rw [circlePrism, ← pushChain_prismChain, ← pushChain_comp]
    refine congrArg (fun F => pushChain F 2 _) (ContinuousMap.ext fun p => ?_)
    exact hinj (hγZ _) (hρZ _) ((hfγ _).trans ((hρ p).trans (R.strip_apply ha hc p)).symm)
  · obtain ⟨θ, s⟩ := q
    induction θ using QuotientAddGroup.induction_on with
    | _ t =>
      refine ⟨(⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, s), rfl, ?_⟩
      refine hinj (hρZ _) (hγZ _)
        ((hρ _).trans ((R.strip_apply ha hc _).trans (Eq.trans ?_ (hfγ (t, s)).symm)))
      have hp : Periodic (R.loop (stripDistance a c s)) 1 := fun t =>
        congrArg T'.extend (R.curve_periodic _ t)
      simpa [Int.self_sub_floor] using hp.sub_int_mul_eq ⌊t⌋ (x := t)
  · obtain ⟨⟨θ, s⟩, u⟩ := q
    induction θ using QuotientAddGroup.induction_on with
    | _ t =>
      rw [hG]
      intro h0
      refine hne _ (projIcc 0 1 zero_le_one u).2 _ (hd s) t ?_
      exact (differential_pullVector (s := fun _ =>
        (H (projIcc 0 1 zero_le_one u) (stripDistance a c s) t : (EuclideanSpace ℝ (Fin 3))))
          (hf _ (hγZ (t, s)))).symm.trans ((congrArg _ h0).trans (map_zero _))
  · obtain ⟨θ, s⟩ := q
    induction θ using QuotientAddGroup.induction_on with
    | _ t =>
      rw [hG, hπ]
      refine hread t s X₁ _ ((congrArg (fun r => H r (stripDistance a c s) t) ?_).trans
        (h01 _ (hd s) t).1)
      simp
  · obtain ⟨θ, s⟩ := q
    induction θ using QuotientAddGroup.induction_on with
    | _ t =>
      rw [hG, hπ]
      refine hread t s X₂ _ ((congrArg (fun r => H r (stripDistance a c s) t) ?_).trans
        (h01 _ (hd s) t).2)
      simp
  · obtain ⟨θ, s⟩ := q
    induction θ using QuotientAddGroup.induction_on with
    | _ t =>
      rw [hG, hπ]
      have hs : stripDistance a c s = a ∨ stripDistance a c s = c :=
        hq.imp (fun (h : s = 0) => h ▸ stripDistance_zero a c)
          (fun (h : s = 1) => h ▸ stripDistance_one a c)
      have e' := hend _ hs _ (projIcc 0 1 zero_le_one u).2 t
      simp only [V]
      rw [e']
      exact (map_add _ _ _).trans (congrArg₂ (· + ·)
        ((map_smul _ _ _).trans (congrArg _ (hread t s X₁ _ rfl)))
        ((map_smul _ _ _).trans (congrArg _ (hread t s X₂ _ rfl))))

/-- Two fields joined on strips without zeros, along segments at their ends, and by segments
without zeros on a further set that holds the ends of the strips have equal degrees on a chain of
the strips and of simplices in that set with boundary where they agree. -/
theorem sphereDegree_eq_of_strips (hf : ∀ x ∈ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hZ : IsOpen Z) (hinj : InjOn f Z) {E O K : Set (EuclideanSpace ℝ (Fin 3))}
        (hE₁ : ContinuousOn (pullVector f X₁) E)
    (hE₂ : ContinuousOn (pullVector f X₂) E) (hOE : O ⊆ E) (hOZ : O ⊆ Z)
    (hseg : ∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • X₁ (f p) + s • X₂ (f p) ≠ 0)
    (hKO : K ⊆ O) (hK : ∀ p ∈ K, X₁ (f p) = X₂ (f p)) {ι : Type*} (J : Finset ι) (n : ι → ℤ)
    (R : ι → RibbonCycle F C δ) {a c : ι → ℝ} (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1)
    (hc : ∀ i, c i ∈ Icc (0 : ℝ) 1) (hac : ∀ i, a i ≤ c i)
        {ρ : ι → C(I × ℝ, (EuclideanSpace ℝ (Fin 3)))}
    (hρZ : ∀ i p, ρ i p ∈ Z ∩ E) (hρ : ∀ i p, f (ρ i p) = (R i).strip (ha i) (hc i) p)
    (hρO : ∀ i (p : I × ℝ), p.2 = 0 ∨ p.2 = 1 → ρ i p ∈ O)
    (hstrip : ∀ i, ∃ H : ∀ (_ : ℝ) (l t : ℝ), TangentSpace (𝓡 3) ((R i).loop l t),
      ContinuousOn (fun z : ℝ × ℝ × ℝ => (⟨(R i).loop z.2.1 z.2.2, H z.1 z.2.1 z.2.2⟩ :
        TangentBundle (𝓡 3) M)) (Icc 0 1 ×ˢ (Icc (a i) (c i) ×ˢ univ)) ∧
      (∀ s l t, H s l (t + 1) = H s l t) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (a i) (c i), ∀ t, H s l t ≠ 0) ∧
      (∀ l ∈ Icc (a i) (c i), ∀ t,
        H 0 l t = X₁ ((R i).loop l t) ∧ H 1 l t = X₂ ((R i).loop l t)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s (a i) t = X₁ ((R i).loop (a i) t)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, H s (c i) t =
        (1 - s) • X₁ ((R i).loop (c i) t) + s • X₂ ((R i).loop (c i) t))
    {Sout : singularChains (EuclideanSpace ℝ (Fin 3)) 2} (hSout : Sout ∈ chainsWithin O 2)
        {S : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hS : S = ∑ i ∈ J, n i •
      pushChain (ρ i) 2 (prismChain I 1 1 (pathSimplex (ContinuousMap.id I)).toChain) + Sout)
    (hSK : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S ∈ chainsWithin K 1)
        {cb : singularChains (EuclideanSpace ℝ (Fin 3)) 2}
    (hcb : cb ∈ chainsWithin ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) 2)
    (hb : singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 cb = fieldPush (pullVector f X₁) 1
        (singularBoundary (EuclideanSpace ℝ (Fin 3)) 1 S)) :
    sphereDegree (fieldPush (pullVector f X₁) 2 S - cb) =
      sphereDegree (fieldPush (pullVector f X₂) 2 S - cb) := by
  classical
  have hseg' : ∀ p ∈ O, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • pullVector f X₁ p + s • pullVector f X₂ p ≠ 0 := fun p hp s hs h0 =>
    hseg p hp s hs (by
      have h := congrArg (differential (𝓡 3) (𝓡 3) f p) h0
      rw [map_add, map_smul, map_smul, differential_pullVector (hf p (hOZ hp)),
        differential_pullVector (hf p (hOZ hp)), map_zero] at h
      exact h)
  -- the inner ends carry the segment, as the fields agree there
  have hpiece : ∀ i, ∃ (π : C(AddCircle (1 : ℝ) × ℝ, (EuclideanSpace ℝ (Fin 3))))
      (G : C((AddCircle (1 : ℝ) × ℝ) × ℝ, (EuclideanSpace ℝ (Fin 3)))), _ := fun i => by
    obtain ⟨H, hH, hper, hne, h01, hin, hout⟩ := hstrip i
    refine (R i).exists_stripPiece hf hZ hinj (ha i) (hc i) (hac i) (fun p => (hρZ i p).1) (hρ i)
      hH hper hne h01 fun l hl s hs t => ?_
    rcases hl with rfl | rfl
    · have h1 := (h01 (a i) ⟨le_rfl, hac i⟩ t).2
      rw [hin s hs t, ← h1, hin 1 ⟨zero_le_one, le_rfl⟩ t]
      module
    · exact hout s hs t
  choose π G hπ hrange hG hG0 hG1 hGA using hpiece
  refine sphereDegree_fieldPush_eq_of_pieces hE₁ hE₂ hOE hseg' hKO
    (fun p hp => by simp only [pullVector, hK p hp]) J n π (fun i q => ?_) G hG hG0 hG1
    (fun _ => {q | q.2 = 0 ∨ q.2 = 1}) (fun i q hq => ?_) hGA (fun _ => circlePrism)
    (fun _ => singularBoundary_circlePrism) hSout ?_ hSK hcb hb
  · obtain ⟨p, -, hp⟩ := hrange i q
    exact hp ▸ (hρZ i p).2
  · obtain ⟨p, hp2, hp⟩ := hrange i q
    exact hp ▸ hρO i p (hp2.symm ▸ hq)
  · simp only [hS, hπ]

end Canon.SmoothTriangulation.RibbonCycle

end
