import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap

/-!
# Renaming twice

The signs of two reorderings multiply to that of the composite reordering, and the renaming
cylinders compose, so the formal maps of relabellings compose to that of the composite relabelling.
-/

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

/-- The inversions of two maps one after the other have the parity of those of the composite. -/
theorem even_inversionsOn_comp {l m n : ℕ} {f : Fin l → Fin m} {g : Fin m → Fin n}
    (hf : Function.Injective f) (hg : Function.Injective g) (B : Finset (Fin l)) :
    Even (inversionsOn f B + inversionsOn g (B.image f) + inversionsOn (g ∘ f) B) := by
  simp only [inversionsOn]
  simp only [Finset.sum_image fun _ _ _ _ h => hf h, Function.comp_apply]
  have hsplit : ∀ x y : Fin l,
      (if f x < f y ∧ g (f y) < g (f x) then 1 else 0 : ℕ) =
        (if x < y ∧ (f x < f y ∧ g (f y) < g (f x)) then 1 else 0) +
          if y < x ∧ (f x < f y ∧ g (f y) < g (f x)) then 1 else 0 := by
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp [h, h.not_gt]
  simp only [hsplit, Finset.sum_add_distrib]
  conv in ∑ x ∈ B, ∑ y ∈ B, if y < x ∧ _ then 1 else 0 => rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.even_sum _ fun x _ => Finset.even_sum _ fun y _ => ?_
  by_cases hxy : x < y
  · rcases lt_or_gt_of_ne (hf.ne hxy.ne) with h | h <;>
      rcases lt_or_gt_of_ne (hg.ne (hf.ne hxy.ne)) with h' | h' <;>
      simp [hxy, h, h', h.not_gt, h'.not_gt]
  · simp [hxy]

variable (k : Type*) [CommRing k] {D D' D'' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar)
  {M : D.Relabelling D'} {N : D'.Relabelling D''} {P : D.Relabelling D''}
  (hc : ∀ c, P.crossing c = N.crossing (M.crossing c))
  (hk : ∀ i, P.circle i = N.circle (M.circle i))

include hc hk in
/-- The point of the composite relabelling is the point of the point. -/
theorem point_of_comp (p : MarkedPoint D.toUnorientedDiagram) :
    P.point p = N.point (M.point p) := by
  rcases p with ⟨c, j⟩ | i
  · exact congrArg Sum.inl (Prod.ext (hc c) rfl)
  · exact congrArg Sum.inr (hk i)

include hc in
theorem image_crossing_of_comp (B : Finset (Fin D.numCrossings)) :
    B.image P.crossing = (B.image M.crossing).image N.crossing := by
  rw [Finset.image_image]
  exact Finset.image_congr fun c _ => hc c

include hc hk in
/-- The signed renaming cylinders compose to those of the composite. -/
theorem relabelEntry_comp_relabelEntry (B : Finset (Fin D.numCrossings))
    (B'' : Finset (Fin D''.numCrossings)) :
    MovieStep.relabelEntry k hD hD' M B (B.image M.crossing) ≫
        MovieStep.relabelEntry k hD' hD'' N (B.image M.crossing) B'' =
      MovieStep.relabelEntry k hD hD'' P B B'' := by
  classical
  by_cases h : B'' = B.image P.crossing
  swap
  · rw [show MovieStep.relabelEntry k hD hD'' P B B'' = 0 from if_neg h,
      show MovieStep.relabelEntry k hD' hD'' N (B.image M.crossing) B'' = 0 from
        if_neg fun e => h (e.trans (image_crossing_of_comp hc B).symm)]
    exact Limits.comp_zero
  subst h
  refine (congrArg₂ (· ≫ ·) ((if_pos rfl).trans (congrArg _ (pointSurface_relabel k hD hD' M B)))
    (show MovieStep.relabelEntry k hD' hD'' N (B.image M.crossing) (B.image P.crossing) = _ from
      if_pos (image_crossing_of_comp hc B))).trans (Eq.trans ?_ (if_pos rfl).symm)
  have hcomp :
      UndottedCob.ofCobordism
          (Cobordism.relabel (relabelCircle hD hD' M B) (relabel_matching hD hD' M B))
          (UndottedCob.isUndotted_relabel _ _) ≫
        pointSurface k hD' hD'' (B.image M.crossing) (B.image P.crossing)
          (fun p q => q = N.point p) =
      pointSurface k hD hD'' B (B.image P.crossing) fun p q => q = P.point p := by
    rw [pointSurface_relabel k hD hD'' P B]
    let ε : (stateSmoothing hD' (B.image M.crossing)).Circle ≃
        (stateSmoothing hD'' (B.image P.crossing)).Circle :=
      (relabelCircle hD hD' M B).symm.trans (relabelCircle hD hD'' P B)
    have hm : (stateSmoothing hD'' (B.image P.crossing)).matching =
        (stateSmoothing hD' (B.image M.crossing)).matching :=
      (relabel_matching hD hD'' P B).trans (relabel_matching hD hD' M B).symm
    have hN : pointSurface k hD' hD'' (B.image M.crossing) (B.image P.crossing)
        (fun p q => q = N.point p) =
          UndottedCob.ofCobordism (Cobordism.relabel ε hm) (UndottedCob.isUndotted_relabel _ _) :=
      pointSurface_eq_relabel k hD' hD'' _ ε hm fun p => by
        obtain ⟨p, rfl⟩ : ∃ p₀, M.point p₀ = p :=
          (slotMatch_point M) ▸ M.slotMatch.point.surjective p
        show relabelCircle hD hD'' P B ((relabelCircle hD hD' M B).symm _) = _
        rw [← relabelCircle_closedCircleOf hD hD' M B p, Equiv.symm_apply_apply,
          relabelCircle_closedCircleOf hD hD'' P B p, point_of_comp hc hk p]
    rw [hN]
    refine (UndottedCob.ofCobordism_comp _ _ _ _).trans ?_
    congr 1
    refine (Cobordism.relabel_comp_relabel _ _ _ _).trans ?_
    congr 1
    exact Equiv.ext fun C => congrArg (relabelCircle hD hD'' P B)
      ((relabelCircle hD hD' M B).symm_apply_apply C)
  refine (Linear.smul_comp _ _ _ _ _ _).trans ((congrArg _ (Linear.comp_smul _ _ _ _ _ _)).trans ?_)
  refine (smul_smul _ _ _).trans ((congrArg₂ (· • ·) (pow_add (-1 : k) _ _).symm hcomp).trans ?_)
  congr 1
  refine neg_one_pow_congr ?_
  have h := even_inversionsOn_comp M.crossing.injective N.crossing.injective B
  rw [show (N.crossing ∘ M.crossing : Fin D.numCrossings → Fin D''.numCrossings) = P.crossing from
    funext fun c => (hc c).symm] at h
  rw [Nat.even_add, Nat.even_add] at h
  rw [Nat.even_add]
  tauto

include hc hk in
/-- The formal maps of two relabellings compose to that of the composite relabelling. -/
theorem isFormalStepMap_relabel_comp
    {φ : (VirtualTangleDiagram.ofLinkDiagram D).bracket k hD ⟶
      (VirtualTangleDiagram.ofLinkDiagram D').bracket k hD'}
    {ψ : (VirtualTangleDiagram.ofLinkDiagram D').bracket k hD' ⟶
      (VirtualTangleDiagram.ofLinkDiagram D'').bracket k hD''}
    (hφ : (MovieStep.relabel M).IsFormalStepMap k hD hD' φ)
    (hψ : (MovieStep.relabel N).IsFormalStepMap k hD' hD'' ψ) :
    (MovieStep.relabel P).IsFormalStepMap k hD hD'' (φ ≫ ψ) := by
  classical
  intro r B B''
  have hmid : (((layerState B).image M.crossing).card : ℤ) -
      (VirtualTangleDiagram.ofLinkDiagram D').numNegative = r := by
    rw [Finset.card_image_of_injective _ M.crossing.injective,
      show (VirtualTangleDiagram.ofLinkDiagram D').numNegative =
        (VirtualTangleDiagram.ofLinkDiagram D).numNegative from numNegative_eq_of_relabelling M]
    exact B.2
  refine (Mat_.comp_apply (φ.f r) (ψ.f r) B B'').trans ((Finset.sum_eq_single
    (⟨_, hmid⟩ : (VirtualTangleDiagram.ofLinkDiagram D').Layer r) (fun A _ hA => ?_)
    fun h => absurd (Finset.mem_univ _) h).trans ?_)
  · exact (congrArg (· ≫ ψ.f r A B'') ((hφ r B A).trans (if_neg fun e => hA (Subtype.ext e)))).trans
      Limits.zero_comp
  · exact (congrArg₂ (· ≫ ·) (hφ r B ⟨_, hmid⟩) (hψ r ⟨_, hmid⟩ B'')).trans
      (relabelEntry_comp_relabelEntry k hD hD' hD'' hc hk (layerState B) (layerState B''))

end Canon.LinkHomology
