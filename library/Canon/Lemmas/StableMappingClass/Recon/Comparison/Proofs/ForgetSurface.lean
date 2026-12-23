/-
Forgetting a point over the smooth curves without automorphisms is a surface fibration.
-/
import Canon.Lemmas.StableMappingClass.Recon.Comparison.FibreDegree
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ForgetFibration
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ForgetPushforward
import Canon.Lemmas.StableMappingClass.Recon.Comparison.SurfaceFibre
import Canon.Lemmas.StableMappingClass.Recon.Transfer.Proofs.TopBundle

/-!
# The surface fibration of forgetting a point

On copies in `Type` of the spaces of stable curves let a class `e` of degree two push forward to
a non-zero number along forgetting a point.  Over the smooth curves without automorphisms the
preimage of a small ball is its product with the curve, so `e`, which is no coboundary there, is
none on the curve.  Forgetting is thus a surface fibration there, detected by `e`.

## Main results

* `StableMappingClass.Recon.isSurfaceFibration_forget`: the fibration.
* `StableMappingClass.Recon.IsForgetCopy.isSurfaceFibration`: on copies of Deligne–Mumford data.
-/

open CategoryTheory Simplicial Opposite Function Set Metric
open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
open StableMappingClass.FibreTransfer
open scoped Topology

noncomputable section

namespace StableMappingClass.Recon

/-- Homotopic maps pull a cocycle back to cochains with equal values on cycles. -/
theorem linearCombination_cochainMap_eq_of_homotopic {X W : Type} [TopologicalSpace X]
    [TopologicalSpace W] {f f' : C(W, X)} (H : f.Homotopic f') (e : singularCocyclesB ℂ X ℂ 2)
    {w : singularChain W 2} (hw : singularChainBoundary W 2 w = 0) :
    Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ 2 f e.1) w =
      Finsupp.linearCombination ℤ (singularCochainMap ℂ ℂ 2 f' e.1) w := by
  obtain ⟨H⟩ := H
  obtain ⟨u, hu⟩ := singularCochainMap_sub_mem_singularCoboundaries ℂ ℂ 2 H e
  rw [← sub_eq_zero, ← linearCombination_sub_cochain, ← hu]
  exact (linearCombination_singularCoboundary_eq 1 u w).trans (by rw [hw, map_zero])

variable {g m : ℕ} (h : 2 < 2 * g + (m + 1)) {d : ℕ} {X Y : Type} [TopologicalSpace X]
  [T2Space X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {weight : X → ℕ} {chart : X → OrbifoldChart (d + 1) X} {weight' : Y → ℕ}
  {chart' : Y → OrbifoldChart d Y} {p : C(X, Y)} {e : singularCocyclesB ℂ X ℂ 2} {κ : ℂ}
  (a : X ≃ₜ StableNodalCurve.Moduli g (m + 2)) (b : Y ≃ₜ StableNodalCurve.Moduli g (m + 1))
  (hab : ∀ x, b (p x) = forgetClass h (a x))

include hab

omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] in
/-- The fibres over the smooth curves without automorphisms are path connected. -/
theorem isPathConnected_fibre_forget {y : Y} (hy : y ∈ b ⁻¹' freeSmoothLocus g (m + 1)) :
    IsPathConnected (p ⁻¹' {y}) := by
  rw [show p ⁻¹' {y} = a ⁻¹' (forgetMap h ⁻¹' {b y}) by
    ext x
    exact (b.injective.eq_iff.symm.trans (by rw [hab x]) : p x = y ↔ forgetClass h (a x) = b y)]
  exact a.isPathConnected_preimage.2 (isPathConnected_fibre_forgetClass h hy)

omit [T2Space X] [CompactSpace X] [T2Space Y] [CompactSpace Y] in
/-- Forgetting restricted to the smooth curves without automorphisms is a Serre fibration. -/
theorem isSerreFibration_forget :
    DeltaGeneratedQuillen.IsSerreFibration
      (p.restrictPreimage (b ⁻¹' freeSmoothLocus g (m + 1))) := by
  intro n g₀ H hH
  let u : C(p ⁻¹' (b ⁻¹' freeSmoothLocus g (m + 1)), forgetMap h ⁻¹' freeSmoothLocus g (m + 1)) :=
    ⟨fun x => ⟨a x.1, show forgetClass h (a x.1) ∈ freeSmoothLocus g (m + 1) by
      rw [← hab]; exact x.2⟩, by fun_prop⟩
  let v : C(b ⁻¹' freeSmoothLocus g (m + 1), freeSmoothLocus g (m + 1)) :=
    ⟨fun y => ⟨b y.1, y.2⟩, by fun_prop⟩
  obtain ⟨G, hG₀, hG⟩ := isSerreFibration_forgetClass h n (u.comp g₀) (v.comp H) fun c =>
    Subtype.ext ((congrArg (fun y : b ⁻¹' freeSmoothLocus g (m + 1) => b y.1) (hH c)).trans (hab _))
  have hp : ∀ q, b (p (a.symm (G q).1)) = b (H q).1 := fun q =>
    ((hab _).trans (congrArg (forgetClass h) (a.apply_symm_apply _))).trans
      (congrArg Subtype.val (ContinuousMap.congr_fun hG q))
  refine ⟨⟨fun q => ⟨a.symm (G q).1, show b (p _) ∈ freeSmoothLocus g (m + 1) by
    rw [hp q]; exact (H q).2⟩, by fun_prop⟩,
    fun c => Subtype.ext ?_, ContinuousMap.ext fun q => Subtype.ext (b.injective (hp q))⟩
  exact (congrArg (fun z => a.symm z.1) (hG₀ c)).trans (a.symm_apply_apply _)

/-- **The fibre over a smooth curve without automorphisms**: it is an orbifold of dimension one,
connected, and a class pushing forward to a non-zero number is no coboundary on it. -/
theorem fibre_conditions (h₁ : IsOrbifoldAtlas weight chart)
    (h₂ : IsOrbifoldAtlas weight' chart') (hd : d ≠ 0) (hκ : κ ≠ 0)
    (he : IsPushforward p h₁.integral h₂.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk e))
      (κ • 1))
    (y : b ⁻¹' freeSmoothLocus g (m + 1)) :
    let F := ((p.restrictPreimage (b ⁻¹' freeSmoothLocus g (m + 1))) ⁻¹' {y} : Set _)
    CompactSpace F ∧ ConnectedSpace F ∧
      (∃ chart : F → OrbifoldChart 1 F, IsOrbifoldAtlas (fun _ => 1) chart) ∧
      singularCochainMap ℂ ℂ 2 ⟨fun x : F => x.1.1, by fun_prop⟩ e.1 ∉
        singularCoboundariesB ℂ F ℂ 2 := by
  intro F
  obtain ⟨C, D, δ, φ, G, hC, -, hφ, hG, hfor, hnhds, hsub, hrange⟩ := exists_productMap h y.2
  obtain ⟨b₀, hb₀⟩ := interior_subset (mem_interior_iff_mem_nhds.2 hnhds)
  have := C.compactSpace
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have hp : ∀ q, b (p (a.symm (G q))) = φ q.1 := fun q => by
    rw [hab, a.apply_symm_apply, hfor]
  let f : C.carrier → F := fun x => ⟨⟨a.symm (G (b₀, x)), by
    change b (p _) ∈ freeSmoothLocus g (m + 1)
    rw [hp]
    exact hsub ⟨b₀, rfl⟩⟩, Subtype.ext (b.injective ((hp _).trans hb₀))⟩
  have hf : Bijective f := by
    refine ⟨fun x x' hxx => (Prod.ext_iff.1 (hG.injective (a.symm.injective
      (congrArg (fun z : F => z.1.1) hxx)))).2, fun z => ?_⟩
    have hz : forgetClass h (a z.1.1) = b y.1 :=
      (hab _).symm.trans (congrArg (fun w : b ⁻¹' freeSmoothLocus g (m + 1) => b w.1) z.2)
    obtain ⟨⟨b', x⟩, hq⟩ := hrange.symm.subset
      (show a z.1.1 ∈ forgetClass h ⁻¹' range φ from ⟨b₀, hb₀.trans hz.symm⟩)
    obtain rfl : b' = b₀ := hφ.injective (by
      rw [hb₀, ← hz, ← hq, hfor])
    exact ⟨x, Subtype.ext (Subtype.ext ((congrArg a.symm hq).trans (a.symm_apply_apply _)))⟩
  have hfc : Continuous f :=
    ((a.symm.continuous.comp (hG.continuous.comp (by fun_prop))).subtype_mk _).subtype_mk _
  let Φ : C.carrier ≃ₜ F :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf) hfc
  refine ⟨Φ.compactSpace, Φ.surjective.connectedSpace Φ.continuous,
    exists_isOrbifoldAtlas_of_homeomorph Φ, fun hex => ?_⟩
  let V := b ⁻¹' interior (range φ)
  obtain ⟨w, hw, hwe⟩ := exists_cycle_linearCombination_ne_zero h₁ h₂ hd hκ he
    (isOpen_interior.preimage b.continuous : IsOpen V) (y := y.1)
    (mem_interior_iff_mem_nhds.2 hnhds)
  have hmem : ∀ x : p ⁻¹' V, a x.1 ∈ range G := fun x => hrange.symm.subset
    (show forgetClass h (a x.1) ∈ range φ from hab x.1 ▸ interior_subset x.2)
  let s : C(p ⁻¹' V, closedBall (0 : Fin D → ℂ) δ × C.carrier) :=
    ⟨fun x => hG.toHomeomorph.symm ⟨a x.1, hmem x⟩, by fun_prop⟩
  let Ψ : C(closedBall (0 : Fin D → ℂ) δ × C.carrier, X) :=
    (a.symm : C(_, X)).comp ⟨G, hG.continuous⟩
  let i : C(F, X) := ⟨fun x => x.1.1, by fun_prop⟩
  let r : C(p ⁻¹' V, F) := ⟨fun x => f (s x).2, hfc.comp (continuous_snd.comp s.continuous)⟩
  have hΨs : Ψ.comp s = (ContinuousMap.id X).restrict (p ⁻¹' V) := ContinuousMap.ext fun x =>
    (congrArg a.symm
      (congrArg Subtype.val (hG.toHomeomorph.apply_symm_apply ⟨a x.1, hmem x⟩))).trans
      (a.symm_apply_apply _)
  let S : C(closedBall (0 : Fin D → ℂ) δ × C.carrier, closedBall (0 : Fin D → ℂ) δ × C.carrier) :=
    ⟨fun q => (b₀, q.2), by fun_prop⟩
  have H : (ContinuousMap.id _).Homotopic S := ⟨
    { toFun := fun q => (⟨(1 - (q.1 : ℝ)) • q.2.1.1 + (q.1 : ℝ) • b₀.1,
        (convex_closedBall _ _) q.2.1.2 b₀.2 (sub_nonneg.2 q.1.2.2) q.1.2.1 (by ring)⟩, q.2.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun q => by simp
      map_one_left := fun q => by simp [S] }⟩
  have H' : ((ContinuousMap.id X).restrict (p ⁻¹' V)).Homotopic (i.comp r) := by
    rw [← hΨs]
    exact ((ContinuousMap.Homotopic.refl Ψ).comp (H.comp (ContinuousMap.Homotopic.refl s)) :
      (Ψ.comp ((ContinuousMap.id _).comp s)).Homotopic (Ψ.comp (S.comp s)))
  obtain ⟨u, hu⟩ := hex
  refine hwe ((linearCombination_cochainMap_eq_of_homotopic H' e hw).trans ?_)
  have hri : singularCochainMap ℂ ℂ 2 (i.comp r) e.1 =
      singularCoboundary ℂ (p ⁻¹' V) ℂ 1 (singularCochainMap ℂ ℂ 1 r u) := by
    rw [← singularCochainMap_singularCoboundary, hu]
    rfl
  rw [hri]
  exact (linearCombination_singularCoboundary_eq 1 _ w).trans (by rw [hw, map_zero])

/-- **Forgetting a point is a surface fibration over the smooth curves without automorphisms**,
detected by a class pushing forward to a non-zero number. -/
theorem isSurfaceFibration_forget (h₁ : IsOrbifoldAtlas weight chart)
    (h₂ : IsOrbifoldAtlas weight' chart') (hd : d ≠ 0) (hκ : κ ≠ 0)
    (he : IsPushforward p h₁.integral h₂.integral (ComplexCohomology.of 2 (Submodule.Quotient.mk e))
      (κ • 1)) :
    IsSurfaceFibration (restrictOver p (b ⁻¹' freeSmoothLocus g (m + 1)))
      (singularCochainMap ℂ ℂ 2
        ((ContinuousMap.id X).restrict (p ⁻¹' (b ⁻¹' freeSmoothLocus g (m + 1)))) e.1) := by
  have he' : ∀ {W : Type} [TopologicalSpace W] (f : C(W, X)),
      singularCoboundary ℂ W ℂ 2 (singularCochainMap ℂ ℂ 2 f e.1) = 0 := fun f => by
    rw [← singularCochainMap_singularCoboundary, mem_singularCocycles_iff.1 e.2, map_zero]
  refine isSurfaceFibration_toSSet_map
    (TopCat.ofHom (p.restrictPreimage (b ⁻¹' freeSmoothLocus g (m + 1))))
    (isSerreFibration_forget h a b hab) (he' _) (fun y j z hz => ?_) (fun y z hz h0 => ?_)
    fun y => ?_
  all_goals obtain ⟨_, _, ⟨c, hc⟩, hne⟩ := fibre_conditions h a b hab h₁ h₂ hd hκ he y
  · exact exists_chainBoundary_eq_of_three_le hc hz
  · exact exists_chainBoundary_eq_of_value_eq_zero hc (he' _) hne hz h0
  · exact exists_cycle_value_eq_one hne

omit hab

/-- **The surface fibration of copies of forgetting** over the smooth curves without
automorphisms: the open set and its two properties. -/
theorem IsForgetCopy.isSurfaceFibration {M : ModuliIntersectionData.{1}}
    (eM : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      eM g n (M.forget h x) = forgetClass h (eM g (n + 1) x))
    {a : X ≃ₜ M.space g (m + 2)} {b : Y ≃ₜ M.space g (m + 1)}
    (hc : IsForgetCopy M h a b p e) :
    let U := (fun y => eM g (m + 1) (b y)) ⁻¹' freeSmoothLocus g (m + 1)
    IsOpen U ∧ (∀ y ∈ U, IsPathConnected (p ⁻¹' {y})) ∧
      IsSurfaceFibration (restrictOver p U)
        (singularCochainMap ℂ ℂ 2 ((ContinuousMap.id X).restrict (p ⁻¹' U)) e.1) := by
  obtain ⟨hcomm, d, weight, chart, weight', chart', h₁, h₂, hd, -, -, he⟩ := hc
  let a' := a.trans (eM g (m + 2))
  let b' := b.trans (eM g (m + 1))
  have hab' : ∀ x, b' (p x) = forgetClass h (a' x) := fun x =>
    (congrArg (eM g (m + 1)) (ContinuousMap.congr_fun hcomm x).symm).trans (hf g (m + 1) h (a x))
  exact ⟨(isOpen_freeSmoothLocus h).preimage b'.continuous,
    fun _ hy => isPathConnected_fibre_forget h a' b' hab' hy,
    isSurfaceFibration_forget h a' b' hab' h₁ h₂ hd one_ne_zero (by rwa [one_smul])⟩

end StableMappingClass.Recon
