import Canon.Models.KinkedUnknotBand
import Canon.Models.KinkedUnknotResolutions
import Canon.Models.UnknotCable
import Canon.Topology.Knot.ColoredJones.KauffmanBracket.MultiBracketValue


noncomputable section

namespace KinkedUnknotTie

open Set LaurentPolynomial unitInterval Real KinkedUnknotModel Khovanov

theorem kinkBand_isBlackboardRibbon (c : ℝ) (hc : c ≠ 0) :
    (kinkBand c hc).IsBlackboardRibbon (kinkDiagram c hc) := by
  refine ⟨Equiv.ofUnique Unit (Fin 1), fun k t => ⟨?_, fun s => ?_⟩⟩
  · simp only [FramedLink.core, kinkBand, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      kinkDiagram, kinkFun, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring
  · refine ⟨(((FramedLink.band s : I) : ℝ) - 1 / 2) / 100 / (2 * π), ?_⟩
    have hv : ∀ (i : Fin (kinkDiagram c hc).n) (r : ℝ), (kinkDiagram c hc).velocity i r =
        (2 * π * (cos (2 * π * r) ^ 2 - sin (2 * π * r) ^ 2), 2 * π * cos (2 * π * r)) :=
      fun _ r => kinkFun_velocity c r
    rw [hv]
    have hπ := Real.pi_pos
    simp only [FramedLink.ribbonMap, kinkBand, ContinuousMap.coe_mk, kinkDiagram, kinkFun,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only
      field_simp
    · simp only
      field_simp
    · simp only
      ring

theorem posKinkBand_isBlackboardLinkOf : posKinkBand.IsBlackboardLinkOf posKink :=
  ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    image_id _⟩, kinkBand_isBlackboardRibbon (-1) (by norm_num)⟩

theorem negKinkBand_isBlackboardLinkOf : negKinkBand.IsBlackboardLinkOf negKink :=
  ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
    image_id _⟩, kinkBand_isBlackboardRibbon 1 one_ne_zero⟩

theorem parallelCopy_one (j : Fin 1) : FramedLink.parallelCopy 1 j = ContinuousMap.id _ := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  refine ContinuousMap.ext fun x => Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  norm_num [FramedLink.parallelCopy]

theorem cable_one_toFun {M : Type*} [TopologicalSpace M] (L : FramedLink M) (k : L.ι)
    (j : Fin 1) : (L.cable fun _ => 1).toFun ⟨k, j⟩ = L.toFun k := by
  show (L.toFun k).comp (FramedLink.parallelCopy 1 j) = L.toFun k
  rw [parallelCopy_one, ContinuousMap.comp_id]

theorem ribbon_cable_one {M : Type*} [TopologicalSpace M] (L : FramedLink M) :
    (L.cable fun _ => 1).ribbon = L.ribbon := by
  ext x
  constructor
  · rintro ⟨⟨k, j⟩, θ, s, rfl⟩
    exact ⟨k, θ, s, by rw [cable_one_toFun]⟩
  · rintro ⟨k, θ, s, rfl⟩
    exact ⟨⟨k, 0⟩, θ, s, by rw [cable_one_toFun]⟩

theorem isBlackboardRibbon_cable_one {L : FramedLink (ℝ × ℝ × ℝ)} {D : PlaneDiagram}
    (h : L.IsBlackboardRibbon D) : (L.cable fun _ => 1).IsBlackboardRibbon D := by
  obtain ⟨e, he⟩ := h
  let f : (Σ _ : L.ι, Fin 1) ≃ L.ι :=
    { toFun := fun a => a.1
      invFun := fun k => ⟨k, 0⟩
      left_inv := fun a => by
        obtain ⟨k, j⟩ := a
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rfl
      right_inv := fun _ => rfl }
  refine ⟨f.trans e, fun ⟨k, j⟩ t => ?_⟩
  have hc : (L.cable fun _ => 1).core ⟨k, j⟩ = L.core k := by
    simp only [FramedLink.core, cable_one_toFun]
  have hr : ∀ x, (L.cable fun _ => 1).ribbonMap (⟨k, j⟩, x) = L.ribbonMap (k, x) := by
    intro x
    simp only [FramedLink.ribbonMap, cable_one_toFun]
  simp only [hc, hr]
  exact he k t

theorem isBlackboardRibbon_of_isBlackboardCable_one {L : FramedLink (ℝ × ℝ × ℝ)}
    {D D' : PlaneDiagram} (hR : L.IsBlackboardRibbon D) (hc : D.IsBlackboardCable 1 D') :
    L.IsBlackboardRibbon D' := by
  obtain ⟨ε, -, e, hA, -⟩ := hc
  have hf : ∀ k, D'.toFun k = D.toFun (e k).1 := fun k => funext fun t => by
    have h0 : (((e k).2 : ℕ) : ℝ) = 0 := by
      rw [Subsingleton.elim (e k).2 0]
      simp
    rw [hA k t, h0, mul_zero, zero_smul, add_zero]
  have hv : ∀ k t, D'.velocity k t = D.velocity (e k).1 t := fun k t => by
    simp only [PlaneDiagram.velocity, hf k]
  obtain ⟨g, hg⟩ := hR
  refine ⟨g.trans ((Equiv.prodUnique (Fin D.n) (Fin 1)).symm.trans e.symm), fun k t => ?_⟩
  simp only [Equiv.trans_apply, hf, hv, Equiv.apply_symm_apply, Equiv.prodUnique_symm_apply]
  exact hg k t

theorem blackboardCableTie_le_one (K : FramedLink (ℝ × ℝ × ℝ)) (D D' : PlaneDiagram) (m : ℕ)
    (hm : m ≤ 1) (hK : K.IsBlackboardLinkOf D) (hc : D.IsBlackboardCable m D') :
    (K.cable fun _ => m).IsBlackboardLinkOf D' := by
  interval_cases m
  · obtain ⟨_, _, e, _⟩ := hc
    have h1 : IsEmpty (K.cable fun _ => 0).ι := ⟨fun a => a.2.elim0⟩
    have h2 : IsEmpty (Fin D'.n) := ⟨fun k => (e k).2.elim0⟩
    exact ⟨_, ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩,
      image_id _⟩, Equiv.equivOfIsEmpty _ _, fun k => isEmptyElim k⟩
  · obtain ⟨L', ⟨φ, hφ, himg⟩, hR⟩ := hK
    exact ⟨L'.cable fun _ => 1, ⟨φ, hφ, by rw [ribbon_cable_one, ribbon_cable_one, himg]⟩,
      isBlackboardRibbon_cable_one (isBlackboardRibbon_of_isBlackboardCable_one hR hc)⟩

theorem cable_zero_isBracketValue_iff (L : FramedLink (ℝ × ℝ × ℝ)) (c : ℤ[T;T⁻¹]) :
    (L.cable fun _ => 0).IsBracketValue c ↔ c = 1 :=
  have h : IsEmpty (L.cable fun _ => 0).ι := ⟨fun a => a.2.elim0⟩
  UnknotCableModel.isBracketValue_iff_of_isEmpty _ h c

theorem isBlackboardCable_one_self (D : PlaneDiagram) : D.IsBlackboardCable 1 D := by
  have key : ∀ (x : ℝ) (k : Fin D.n) (t : ℝ), D.toFun k t =
      ((D.toFun ((Equiv.prodUnique (Fin D.n) (Fin 1)).symm k).1 t).1 +
          (x * ((((Equiv.prodUnique (Fin D.n) (Fin 1)).symm k).2 : ℕ) : ℝ)) •
            (-(D.velocity ((Equiv.prodUnique (Fin D.n) (Fin 1)).symm k).1 t).2,
              (D.velocity ((Equiv.prodUnique (Fin D.n) (Fin 1)).symm k).1 t).1),
        (D.toFun ((Equiv.prodUnique (Fin D.n) (Fin 1)).symm k).1 t).2) := by
    intro x k t
    have h0 : ((((Equiv.prodUnique (Fin D.n) (Fin 1)).symm k).2 : ℕ) : ℝ) = 0 := by
      rw [Subsingleton.elim ((Equiv.prodUnique (Fin D.n) (Fin 1)).symm k).2 0]
      simp
    rw [h0, mul_zero, zero_smul, add_zero, Equiv.prodUnique_symm_apply]
  exact ⟨1, one_pos, (Equiv.prodUnique (Fin D.n) (Fin 1)).symm, fun k t => key 1 k t,
    fun δ _ _ => ⟨D, rfl, fun k t => key δ k t⟩⟩

theorem eq_of_isBlackboardCable_one {D D' : PlaneDiagram} (hn : D.n = 1)
    (h : D.IsBlackboardCable 1 D') : D' = D := by
  obtain ⟨ε, -, e, hA, -⟩ := h
  have hn' : D'.n = 1 := by
    have := Fintype.card_congr e
    simpa [hn] using this
  have hf : ∀ k t, D'.toFun k t = D.toFun (Fin.cast (hn'.trans hn.symm) k) t := by
    intro k t
    have h0 : (((e k).2 : ℕ) : ℝ) = 0 := by
      rw [Subsingleton.elim (e k).2 0]
      simp
    have h1 : (e k).1 = Fin.cast (hn'.trans hn.symm) k := by
      have : Subsingleton (Fin D.n) := by
        rw [hn]
        infer_instance
      exact Subsingleton.elim _ _
    rw [hA k t, h0, mul_zero, zero_smul, add_zero, h1]
  obtain ⟨n, f, _, _, _, _, _, _, _⟩ := D
  obtain ⟨n', f', _, _, _, _, _, _, _⟩ := D'
  dsimp only at hn hn' hf
  subst hn hn'
  congr
  funext k t
  rw [hf k t, Fin.cast_eq_self]

theorem isBlackboardCable_zero_empty (D : PlaneDiagram) :
    D.IsBlackboardCable 0 (UnknotCableModel.unknotCableDiagram 0) := by
  have h1 : IsEmpty (Fin (UnknotCableModel.unknotCableDiagram 0).n) := Fin.isEmpty'
  have h2 : IsEmpty (Fin D.n × Fin 0) := ⟨fun a => a.2.elim0⟩
  exact ⟨1, one_pos, Equiv.equivOfIsEmpty _ _, fun k => isEmptyElim k,
    fun _ _ _ => ⟨_, rfl, fun k => isEmptyElim k⟩⟩

end KinkedUnknotTie
