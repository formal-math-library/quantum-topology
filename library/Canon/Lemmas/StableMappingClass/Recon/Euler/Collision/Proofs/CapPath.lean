/-
Cotangent classes of marks that can be pushed off along paths fixed by the motion.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmallCopy
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Proofs.ModuliMap
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.PsiGluing
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.SimplicialPaths
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MovingPoint

/-!
# Paths in the caps

Over families of metrics of a capped surface let the marks move with a point, equivariantly, and
let a path from the `i`-th mark to a point off the marks move with it.  A further point running
along the path gives a family of paths from the section at `i` to the smooth curves.  So `ψ_i`
vanishes on the orbits: for a path inside a cap, which the motion fixes, and for the centre of a
disc against a point of the same cap.

## Main definitions

* `StableMappingClass.Recon.IsEquivariantPath`: the paths.

## Main results

* `StableMappingClass.Recon.cohomologyMap_orbitModuliMap_psiClass_eq_zero`: vanishing on the
  orbits.
-/

open CategoryTheory Opposite Set Filter Topology Function HigherBord AlgebraicTopology
open ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped Manifold ContDiff Simplicial unitInterval

noncomputable section

namespace StableMappingClass.Recon

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Plane X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} (κ : QuantumRep.Capping S X n)
  {o' : Manifold.Orientation (𝓡 2) X} {k m : ℕ}

/-- A path from the mark `i` to a point off the marks, moving with them under homeomorphisms
fixed off the bordered surface. -/
structure IsEquivariantPath {Y : Type} [TopologicalSpace Y] (ι : Y → X)
    (marks : Y → Fin (m + 1) → X) (i : Fin (m + 1)) (q : C(Y × I, X)) : Prop where
  /-- It starts at the mark. -/
  start : ∀ y, q (y, 0) = marks y i
  /-- It ends off the marks. -/
  finish : ∀ y, q (y, 1) ∉ range (marks y)
  /-- The marks depend continuously on the point. -/
  continuous_marks : Continuous marks
  /-- The marks are distinct. -/
  injective_marks : ∀ y, Injective (marks y)
  /-- The marks move with the point. -/
  marks_eq : ∀ (f : X ≃ₜ X), (∀ z ∉ range κ.map, f z = z) → ∀ y y', f (ι y) = ι y' →
    ∀ j, f (marks y j) = marks y' j
  /-- It moves with the point. -/
  path_eq : ∀ (f : X ≃ₜ X), (∀ z ∉ range κ.map, f z = z) → ∀ y y', f (ι y) = ι y' →
    ∀ t, f (q (y, t)) = q (y', t)

variable [ConnectedSpace X]

omit [T2Space S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] in
/-- The class of a curve with one more point is carried along conformal homeomorphisms. -/
theorem IsConformal.pointClass_eq {g g' : MetricField X} {hg : IsMetric g} {hg' : IsMetric g'}
    {f : X ≃ₜ X} (hf : IsConformal o' o' g g' f) {hgen : Surface.genus X = k}
    {M M' : Fin (m + 1) → X} {hM : Injective M} {hM' : Injective M'}
    (hMM : ∀ j, f (M j) = M' j) {hst : 3 ≤ 2 * k + (m + 1)} {pt : StableNodalCurve.Moduli 0 3}
    {x x' : X} (hx : f x = x') :
    pointClass o' hg hgen hM hst pt x = pointClass o' hg' hgen hM' hst pt x' := by
  by_cases h : x ∈ range M
  · obtain ⟨j, hj⟩ := h
    rw [pointClass_of_eq hj, pointClass_of_eq (x := x') (i := j) (by rw [← hMM, hj, hx])]
    exact congrArg _ (hf.mk_structCurve_eq hMM)
  · rw [pointClass_of_notMem h, pointClass_of_notMem (x := x') fun ⟨j, hj⟩ => h
      ⟨j, f.injective ((hMM j).trans (hj.trans hx.symm))⟩]
    refine hf.mk_structCurve_eq fun j => ?_
    induction j using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.snoc_last, hx]
    | cast j => rw [Fin.snoc_castSucc, Fin.snoc_castSucc, hMM]

variable {M : ModuliIntersectionData.{1}} {g₀ : MetricField X}
  (hg₀ : ∀ (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P],
    IsMetricFamilyOn (univ : Set P) fun _ => g₀)
  (hκ : o.Preserves o' κ.map) (hne : (range κ.map)ᶜ.Nonempty)
  {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {ι : Y → X}
  {marks : Y → Fin (m + 1) → X} {i : Fin (m + 1)} {q : C(Y × I, X)}
  (hgen : Surface.genus X = k) (hst : 3 ≤ 2 * k + (m + 1))
  {W : Set (StableNodalCurve.Moduli k (m + 1))}
  (hW : ∀ C : StableNodalCurve k (m + 1), C.nodes = 0 → StableNodalCurve.Moduli.mk C ∈ W)
  (j : C(W, Z))

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The paths as a modulus**: some modulus with values in a space of paths lies over the class of
the curve with the marks. -/
theorem exists_pathModulus (hM : M.IsDeligneMumford) (hq : IsEquivariantPath κ ι marks i q)
    {a : C(Z, M.space k (m + 1))} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel τ x) = relabelMap g τ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    (ha : ∀ x, a (j x) = (e k (m + 1)).symm x.1) (pt : M.space 0 3) :
    ∃ (Z₂ : Type) (_ : TopologicalSpace Z₂) (b : C(Z₂, M.space k (m + 2)))
      (F : ∀ g : MetricField X, IsMetric g → Y → PathSpace M i pt a b),
      IsModulus κ o' ι F ∧ ∀ g hg y, pathBase M i pt a b (F g hg y) =
        j ⟨StableNodalCurve.Moduli.mk
          (structCurve o' hg hgen (marks y) (hq.injective_marks y) hst), hW _ rfl⟩ := by
  obtain ⟨Z₂, i₁, -, -, b, -⟩ :=
    exists_smallCopy hM (g := k) (n := m + 2) (by omega) (by omega)
  let c : C(StableNodalCurve.Moduli k (m + 2), Z₂) :=
    (b.symm : C(M.space k (m + 2), Z₂)).comp
      ((e k (m + 2)).symm : C(StableNodalCurve.Moduli k (m + 2), M.space k (m + 2)))
  have hbc : ∀ x, b (c x) = (e k (m + 2)).symm x := fun x => b.apply_symm_apply _
  let T : ∀ g : MetricField X, IsMetric g → Y → I → Z₂ := fun g hg y t =>
    c (pointClass o' hg hgen (hq.injective_marks y) hst (e 0 3 pt) (q (y, t)))
  have hc : ∀ {P : Type} [TopologicalSpace P] (g : P → MetricField X) (hg : ∀ p, IsMetric (g p)),
      (∀ x₀, ContinuousOn (fun w : P × Plane => metricInChart (g w.1) x₀ w.2)
        (univ ×ˢ (extChartAt (𝓡 2) x₀).target)) → ∀ (x : C(P, Y)) (τ : C(P, I)),
      Continuous fun p => T (g p) (hg p) (x p) (τ p) := fun g hg hcg x τ =>
    c.continuous.comp (continuous_pointClass o' hcg hg hgen
      (hq.continuous_marks.comp x.continuous) (fun _ => hq.injective_marks _) hst (e 0 3 pt)
      (q.continuous.comp (x.continuous.prodMk τ.continuous)))
  have hT : ∀ g (hg : IsMetric g) y, Continuous (T g hg y) := fun g hg y =>
    hc (fun _ => g) (fun _ => hg) (fun x₀ => (hg.contDiffOn x₀).continuousOn.comp
      (f := fun w : I × Plane => ((0 : ℝ), w.2))
      (continuous_const.prodMk continuous_snd).continuousOn fun _ hw => ⟨trivial, hw.2⟩)
      (ContinuousMap.const _ y) (ContinuousMap.id _)
  let F : ∀ g : MetricField X, IsMetric g → Y → PathSpace M i pt a (b : C(Z₂, _)) :=
    fun g hg y => ⟨(j ⟨StableNodalCurve.Moduli.mk (structCurve o' hg hgen (marks y)
        (hq.injective_marks y) hst), hW _ rfl⟩, ⟨T g hg y, hT g hg y⟩), by
      refine ⟨(hbc _).trans ((e k (m + 2)).symm_apply_eq.2 ?_), ?_⟩
      · rw [apply_sectionMap_eq_moduliSection hr hs, ha, Homeomorph.apply_symm_apply,
          pointClass_of_eq (hq.start y).symm]
      · show b (c _) ∉ _
        rw [hbc, pointClass_of_notMem (hq.finish y)]
        exact symm_mk_notMem_boundary M e hr hs hn rfl⟩
  refine ⟨Z₂, i₁, b, F, ⟨fun d g hg hcg x => ?_, fun {g g'} hg hg' f hf hfix y y' h => ?_⟩,
    fun _ _ _ => rfl⟩
  · refine (((isModulus_mk_structCurve (o' := o') (ι := ι) κ hq.continuous_marks
      hq.injective_marks hq.marks_eq hgen hst hW j).continuous d g hg hcg x).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry (fun s =>
          (⟨T (g s) (hg s) (x s), hT _ _ _⟩ : C(I, Z₂))) ?_)).subtype_mk _
    exact hc (P := Simp d × I) (fun p => g p.1) (fun p => hg p.1)
      (fun x₀ => (hcg x₀).comp (f := fun w : (Simp d × I) × Plane => (w.1.1, w.2))
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun _ hw => ⟨trivial, hw.2⟩)
      (x.comp ⟨Prod.fst, continuous_fst⟩) ⟨Prod.snd, continuous_snd⟩
  · exact Subtype.ext (Prod.ext
      (congrArg j (Subtype.ext (hf.mk_structCurve_eq (hq.marks_eq f hfix y y' h))))
      (ContinuousMap.ext fun t => congrArg c
        (hf.pointClass_eq (hq.marks_eq f hfix y y' h) (hq.path_eq f hfix y y' h t))))

/-- **`ψ_i` vanishes on the orbits** for marks and a path of points fixed by the motion. -/
theorem cohomologyMap_orbitModuliMap_psiClass_eq_zero {pts : Fin (m + 1) → X}
    {γ : C(PUnit × I, X)}
    (hM : M.IsDeligneMumford)
    (hq : IsEquivariantPath κ (fun _ : PUnit => hne.some) (fun _ => pts) i γ)
    {a : C(Z, M.space k (m + 1))} {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}
    (hr : ∀ (g n : ℕ) (τ : Equiv.Perm (Fin n)) (x : M.space g n),
      e g n (M.relabel τ x) = relabelMap g τ (e g n x))
    (hs : ∀ (g₁ n₁ g₂ n₂ g n : ℕ) (h : g₁ + g₂ = g) (h' : n₁ + n₂ = n)
      (x : M.space g₁ (n₁ + 1)) (y : M.space g₂ (n₂ + 1)),
      e g n (M.glueSep h h' (x, y)) = glueSepMap h h' (e g₁ (n₁ + 1) x, e g₂ (n₂ + 1) y))
    (hn : ∀ (g g' n : ℕ) (h : g' + 1 = g) (x : M.space g' (n + 2)),
      e g n (M.glueNonsep h x) = glueNonsepMap h (e g' (n + 2) x))
    (ha : ∀ x, a (j x) = (e k (m + 1)).symm x.1) (pt : M.space 0 3)
    (hG : IsModulus κ o' (fun _ : PUnit => hne.some) fun _ hg _ => j ⟨StableNodalCurve.Moduli.mk
      (structCurve o' hg hgen pts (hq.injective_marks PUnit.unit) hst), hW _ rfl⟩) :
    cohomologyMap ℂ (orbitModuliMap κ hg₀ hκ hne
      (G := fun _ hg => j ⟨StableNodalCurve.Moduli.mk
        (structCurve o' hg hgen pts (hq.injective_marks PUnit.unit) hst), hW _ rfl⟩) hG) 2
      (simplicialClass 2 (cohomologyRingTransport ℂ a (M.psiClass i))) = 0 := by
  obtain ⟨Z₂, _, b, F, hmod, hπ⟩ :=
    exists_pathModulus κ hgen hst hW j hM hq hr hs hn ha pt
  refine cohomologyMap_psiClass_eq_zero_of_paths i pt a b hM (by omega) _
    (orbitModuliMap κ hg₀ hκ hne (G := fun g hg => F g hg PUnit.unit) hmod) ?_
  ext d z
  induction z using Quotient.inductionOn with
  | h z =>
    exact congrArg ((TopCat.of Z).toSSetObjEquiv d).symm
      (show (pathBase M i pt a b).comp (moduliSimplex κ hmod z (.const _ PUnit.unit)) =
          moduliSimplex κ hG z (.const _ PUnit.unit) from
        ContinuousMap.ext fun s => hπ _ (isMetric_metricAt z s) PUnit.unit)

end StableMappingClass.Recon
