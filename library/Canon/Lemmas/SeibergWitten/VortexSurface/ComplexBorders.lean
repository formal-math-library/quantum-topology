/-
Complex further unknowns and equations for the surfaces of a rigid current.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.ComplexTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.ComplexSystem
import Canon.Lemmas.SeibergWitten.VortexSurface.CurrentSurfaces
import Canon.Lemmas.SeibergWitten.VortexSurface.DroppedSurfaces
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitChange
import Canon.Lemmas.SeibergWitten.VortexSurface.TurningEnds

/-!
# Complex unknowns and equations for a rigid current

The complex linear part of the linearised equations of a rigid current becomes uniquely solvable
with finitely many complex unknowns and equations. They are zero near the closed orbits of higher
multiplicity, for the equations on the cylinders over these orbits are uniquely solvable.

## Main result

* `SeibergWitten.VortexSurface.exists_complexBorder_cons`
-/

open EmbeddedContact EmbeddedContact.Ends FarFloer.Taubes Function Manifold3 Set
open FurtherProofs.MonopoleKnot (DataPath)
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

attribute [local instance] NormalGraph.t2Space NormalGraph.isManifold

/-- The members of a finite family with a property, and the others. -/
private theorem exists_injective_range_eq {n : ℕ} (p : Fin n → Prop) :
    ∃ (m m' : ℕ) (f : Fin m → Fin n) (f' : Fin m' → Fin n), Injective f ∧ Injective f' ∧
      range f = {k | p k} ∧ range f' = (range f)ᶜ := by
  classical
  have h1 (s : Finset (Fin n)) : ∃ (m : ℕ) (f : Fin m → Fin n), Injective f ∧ range f = s :=
    ⟨_, s.orderEmbOfFin rfl, (s.orderEmbOfFin rfl).injective, s.range_orderEmbOfFin rfl⟩
  obtain ⟨m, f, hf, hf1⟩ := h1 {k | p k}
  obtain ⟨m', f', hf', hf1'⟩ := h1 {k | ¬ p k}
  refine ⟨m, m', f, f', hf, hf', by simp [hf1], ?_⟩
  rw [hf1, hf1']
  ext k
  simp

/-- The derivatives in the last equation of a chain are small. -/
private theorem _root_.EmbeddedContact.IsRegularChain.norm_apply_le {M : Type*}
    {v : Parametrisation M} [T1Space v.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ}
    {l : v.Domain → ℤ} {X : v.Domain → ℂ} {hX : IsSurfaceField v σ l X} {θ : v.Domain → ℂ}
    {S : v.Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {η : ℝ} {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ} {s : List ℝ}
    (h : IsRegularChain hX θ S η B s B')
    (hB : ∀ z ∈ v.interior, ∀ P, ‖B z (0, P)‖ ≤ 1 / 4 * ‖P‖) {z : v.Domain} (hz : z ∈ v.interior)
    (P : ℂ × ℂ) : ‖B' z (0, P)‖ ≤ 1 / 4 * ‖P‖ := by
  cases s with
  | nil => exact h z hz ▸ hB z hz P
  | cons s l =>
    obtain ⟨B'', -, -, h1⟩ := h
    exact (h1.norm_apply_le z P hz).2

section Orbit

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {X : Y → ℝ × Space →L[ℝ] ℝ × Space} {E : TangentBundle (𝓡 3) Y → Y}
  {C : NormalGraph α J X E} {T : LinearTube e} {A : ℝ → ℂ →L[ℝ] ℂ} {p q : C.curve.Domain}

/-- The complex linear part of the linearised equation of a surface is uniquely solvable. -/
private def IsSolvableGraph (C : NormalGraph α J X E) (δ : ℝ) : Prop :=
  ∀ hB : IsBoundedTerm C.curve (deformedTerm α J X E C.curve C.frame C.field C.function δ 1),
    Bijective (termOperator C.isFramedCurve.isSurfaceField hB)

/-- Cylinders over closed orbits. -/
private theorem IsOrbitGraph.isSolvableGraph (h : IsOrbitGraph C T A p q) (hA : IsSymmetricLoop A)
    {δ : ℝ} (hδ : IsNondegeneratePotential fun t =>
      complexPart (A t) - (δ * T.period) • .id ℝ ℂ) : IsSolvableGraph C δ := by
  intro hB
  have h1 := isSymmetricLoop_complexPart hA
  have h2 := CylinderSystem.isRegular_add h1 (x := fun _ => -(δ * T.period)) continuous_const
    (b := fun _ => -(δ * T.period)) ⟨0, fun _ _ _ => rfl⟩ fun _ =>
      (congrArg IsNondegeneratePotential (funext fun t => by module)).mp hδ
  obtain ⟨K, hK⟩ := exists_norm_le_of_periodic
    (A := fun t => complexPart (A t) + -(δ * T.period) • ContinuousLinearMap.id ℝ ℂ)
    (h1.contDiff.continuous.add continuous_const) fun t => congrArg (· + _) (h1.periodic t)
  refine h.bijective_termOperator h2 ⟨K, fun x => hK x.2⟩ hB fun z hz =>
    ContinuousLinearMap.ext fun w => ?_
  have h3 := h.graphPart_eq δ z w.1 hz
  have h4 := h.fderiv_eq z w hz
  rw [h.function_eq] at h3 ⊢
  rw [deformedTerm, fieldJet_zero, Pi.one_apply, one_smul, add_apply, h4]
  refine (congrArg (_ + ·) h3).trans ?_
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', add_apply,
    smul_apply, ContinuousLinearMap.id_apply, complexPart, sub_apply]
  simp [mulI]
  ring

end Orbit

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {P : DataPath Y}
  {o : Manifold.Orientation (𝓡 3) Y} {α α' : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y} {v : Y → Fin 3 → ℝ} {L L₁ : ℝ}
  {Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y)} {ι : Type*}
  {T : ι → LinearTube (P.frame 0)} {d : FarFloer.Taubes.OrientationData α J}
  (hP : IsFlatPath P o α α' v L₁ T) (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  {R : RigidCurrents d Γ L α' (leftMul (P.isLocalFrameOn 0) v) T}

section Family

variable (hJ : IsCompatibleStructure α J) {n : ℕ}
  {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} (N : OrbitEnds G T)

/-- The ends of some of the surfaces. -/
private def OrbitEnds.comp {m : ℕ} (f : Fin m → Fin n) : OrbitEnds (fun k => G (f k)) T :=
  let j (z : (graphsCurve fun k => G (f k)).Domain) : (graphsCurve G).Domain := ⟨f z.1, z.2⟩
  ⟨fun z => N.orbit (j z), fun z => N.cover (j z), fun z => N.phase (j z), fun z => N.height (j z),
    fun z => N.twist (j z), fun k => N.hasTubeEnd (f k)⟩

private theorem OrbitEnds.limit_eq {p : (graphsCurve G).Domain} {i : ι} (ho : N.orbit p = i)
    (hc : N.cover p = 1) (hp : N.phase p = 0) (ht : N.twist p = 1) :
    N.period p = (T i).period ∧ ∀ B, N.limit p B = framedLoop (T i).period 0 1 (B i) := by
  have h1 : N.period p = (T i).period := by rw [OrbitEnds.period, ho, hc, Nat.cast_one, one_mul]
  exact ⟨h1, fun B => by rw [OrbitEnds.limit, h1, ho, hp, ht]⟩

include hP hα hn hJ

private theorem OrbitEnds.isSymmetricLoop {p : (graphsCurve G).Domain}
    (hp : p ∈ (graphsCurve G).punctures) :
    IsSymmetricLoop (N.limit p fun i t => R.flow i (1, t)) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    (N.hasTubeEnd p.1 p.2 (toSum_mem_punctures.1 hp)).contDiff_frame hP hα hn hJ
  exact (isNondegeneratePotential_framedLoop (T _).period_pos (R.isNondegenerateLoop _ 1) h1 _ h2 h3
    h4).1

private theorem OrbitEnds.isSymmetricLoop_sub {p : (graphsCurve G).Domain}
    (hp : p ∈ (graphsCurve G).punctures) (δ : ℝ) :
    IsSymmetricLoop fun t => complexPart (N.limit p (fun i t => R.flow i (1, t)) t) -
      (δ * N.period p) • .id ℝ ℂ :=
  isSymmetricLoop_sub_smul (isSymmetricLoop_complexPart (N.isSymmetricLoop hP hα hn hJ hp)) _

include N in
/-- The complex linear part of the linearised equations is bounded. -/
private theorem OrbitEnds.isBoundedTerm (δ : ℝ) :
    IsBoundedTerm (graphsCurve G) (graphsTerm G δ 1) :=
  isBoundedTerm_graphsTerm G (N.exists_norm_graphPart_le hP hα hn hJ
    (fun _ => N.isSymmetricLoop hP hα hn hJ) δ) hP.isReebFrame.contMDiff continuous_const
      ⟨1, fun _ => abs_one.le⟩

/-- Complex unknowns and equations for a family of surfaces. -/
private theorem OrbitEnds.exists_complexBorder
    (hd : Pairwise fun a b => Disjoint ((G a).map '' (G a).curve.interior)
      ((G b).map '' (G b).curve.interior)) {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω)
    (hGΩ : ∀ a, (G a).map '' (G a).curve.interior ⊆ Ω) {δ : ℝ}
    (hB : ∀ z ∈ (graphsCurve G).interior, ∀ Q, ‖graphsTerm G δ 1 z (0, Q)‖ ≤ 1 / 4 * ‖Q‖) :
    let A p t := complexPart (N.limit p (fun i t => R.flow i (1, t)) t) -
      (δ * N.period p) • .id ℝ ℂ
    (∀ p ∈ (graphsCurve G).punctures, IsNondegeneratePotential (A p)) →
    ∃ (c : FunctionBorder Y) (κ : ℝ),
      ((∀ i, IsTestField Ω (c.unknown i)) ∧ ∀ i, IsTestField Ω (c.equation i)) ∧
      (graphsSystem G δ 1 A (c.double (-v))).IsRegular (isSurfaceField_graphs G) κ := by
  intro A hA
  obtain ⟨c, κ, hc, hκ, -⟩ := VortexSurface.exists_complexBorder hP hα hn hJ R hd
    (fun a p hp => ⟨_, _, _, _, _, N.hasTubeEnd a p hp⟩) hΩ hGΩ (N.isBoundedTerm hP hα hn hJ δ) hB
    (A := A) (fun p hp => ⟨N.isSymmetricLoop_sub hP hα hn hJ hp δ, hA p hp, fun t z =>
      complexPart_sub_smul_commutes _ _ _⟩) (N.hasEndLoops_one hP hα hn hJ δ)
  exact ⟨c, κ, hc, hκ⟩

/-- Complex unknowns and equations for a family of surfaces. They are zero on some of them. -/
private theorem OrbitEnds.exists_complexBorder_of_bijective {m m' : ℕ} {f : Fin m → Fin n}
    {f' : Fin m' → Fin n} (hf : Injective f) (hf' : Injective f') (hff : range f' = (range f)ᶜ)
    (hd : Pairwise fun a b => Disjoint ((G a).map '' (G a).curve.interior)
      ((G b).map '' (G b).curve.interior)) {Ω : Set (ℝ × Y)} (hΩ : IsOpen Ω)
    (hGΩ : ∀ a, (G (f a)).map '' (G (f a)).curve.interior ⊆ Ω)
    (hGΩ' : ∀ a, ∀ z ∈ (G (f' a)).curve.interior, (G (f' a)).map z ∉ Ω) {δ : ℝ}
    (hT : ∀ a, IsSolvableGraph (G (f' a)) δ)
    (hB : ∀ z ∈ (graphsCurve G).interior, ∀ Q, ‖graphsTerm G δ 1 z (0, Q)‖ ≤ 1 / 4 * ‖Q‖) :
    let A p t := complexPart (N.limit p (fun i t => R.flow i (1, t)) t) -
      (δ * N.period p) • .id ℝ ℂ
    (∀ p ∈ (graphsCurve G).punctures, IsNondegeneratePotential (A p)) →
    ∃ (c : FunctionBorder Y) (κ : ℝ),
      ((∀ i, IsTestField Ω (c.unknown i)) ∧ ∀ i, IsTestField Ω (c.equation i)) ∧
      (graphsSystem G δ 1 A (c.double (-v))).IsRegular (isSurfaceField_graphs G) κ ∧
      ∀ {σ₀ dg} {O : Type} [LinearOrder O] {rk : (graphsCurve G).Domain → O} {ν},
        AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G) rk ν →
          ν (graphsSystem G δ 1 A (c.double (-v))) = 1 := by
  intro A hA
  have hB' := N.isBoundedTerm hP hα hn hJ δ
  have h1 (z : (graphsCurve fun k => G (f k)).Domain) :
      (⟨f z.1, z.2⟩ : (graphsCurve G).Domain) ∈ (graphsCurve G).punctures ↔
        z ∈ (graphsCurve fun k => G (f k)).punctures :=
    (isSubsurface_sum (u := fun k => (G k).curve) hf).mem_punctures z
  have h2 (z : (graphsCurve fun k => G (f k)).Domain) :
      graphsTerm (fun k => G (f k)) δ 1 z = graphsTerm G δ 1 ⟨f z.1, z.2⟩ := rfl
  obtain ⟨c, κ', hc, hκ'⟩ := (N.comp f).exists_complexBorder hP hα hn hJ
    (fun a b hab => hd (hf.ne hab)) hΩ hGΩ (fun z hz Q =>
      (congrArg (fun B : ℂ × ℂ × ℂ →L[ℝ] ℂ => ‖B (0, Q)‖) (h2 z)).trans_le
        (hB _ (mt (h1 z).1 hz) Q)) fun p hp => hA _ ((h1 p).2 hp)
  have h3 {H : ℝ → Y → ℍ[ℝ]} (hH : IsTestField Ω H) (a) (z) (hz : z ∈ (G (f' a)).curve.interior)
      (i : Fin 2) : (if i = 0 then H ((G (f' a)).map z).1 ((G (f' a)).map z).2 else
        H ((G (f' a)).map z).1 ((G (f' a)).map z).2 * imQ ((-v) ((G (f' a)).map z).2)) = 0 := by
    have h4 : H ((G (f' a)).map z).1 ((G (f' a)).map z).2 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => H p.1 p.2)
        fun h => hGΩ' a z hz (hH.2.2 h)
    rw [h4, zero_mul, ite_self]
  have hinv := isInvertible_of_bijective hf hf' hff (A := A) (b := c.double (-v)) (by
    rintro a z hz _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [h3 (hc.1 _) a z hz _, h3 (hc.2 _) a z hz _]) hB' hκ'.isInvertible hT
  obtain ⟨κ, hκ, hx⟩ := exists_mul_norm_le_of_isInvertible hinv
  have hreg : (graphsSystem G δ 1 A (c.double (-v))).IsRegular (isSurfaceField_graphs G) κ :=
    ⟨hB', fun z Q hz => hB z hz Q, fun p hp => N.isSymmetricLoop_sub hP hα hn hJ hp δ, hA,
      N.hasEndLoops_one hP hα hn hJ δ, hκ'.even, hinv, hκ, hx⟩
  exact ⟨c, κ, hc, hreg, eq_one_of_isRegular_double hP hα hn hJ
    (fun a p hp => ⟨_, _, _, _, _, N.hasTubeEnd a p hp⟩)
    (fun p hp t z => complexPart_sub_smul_commutes _ _ _)
    ⟨fun i => ⟨(hc.1 i).1, (hc.1 i).2.1, subset_univ _⟩,
      fun i => ⟨(hc.2 i).1, (hc.2 i).2.1, subset_univ _⟩⟩ hreg⟩

end Family

variable (hJ : IsRegularStructure α J)
  (hX : IsInvariantStructure (leftMul (P.isLocalFrameOn 0) v)) (k : Fin R.card) {n : ℕ}
  {G : Fin n → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition} {i : Fin n → ι}
  (hG : ∀ j, ∃ p q, IsOrbitGraph (G j) (T (i j))
    (framedLoop (T (i j)).period 0 1 fun t => R.flow (i j) (1, t)) p q)

include hG in
/-- The derivatives in the linearised equations of a rigid current are small. -/
private theorem norm_graphsTerm_cons_le (δ : ℝ) :
    let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
      Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G
    ∀ z ∈ (graphsCurve G').interior, ∀ Q, ‖graphsTerm G' δ 1 z (0, Q)‖ ≤ 1 / 4 * ‖Q‖ := by
  intro G'
  have h1 (a : Fin (n + 1)) (z : (G' a).curve.Domain) (Q : ℂ × ℂ) :
      graphsTerm G' δ 1 ⟨a, z⟩ (0, Q) = fderiv ℝ (graphTerm α J (leftMul (P.isLocalFrameOn 0) v)
        R.addition (G' a).curve (G' a).frame (G' a).field z)
          (fieldJet (G' a).field (G' a).function z) (0, Q) := by
    have h1 (A : ℂ × ℂ × ℂ →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℂ) (a : ℝ) :
        (A + a • L.comp (.fst ℝ ℂ (ℂ × ℂ))) (0, Q) = A (0, Q) := by simp
    exact h1 _ _ _
  have h2 (j : Fin n) (z) (hz : z ∈ (G j).curve.interior) (Q : ℂ × ℂ) :
      fderiv ℝ (graphTerm α J (leftMul (P.isLocalFrameOn 0) v) R.addition (G j).curve (G j).frame
        (G j).field z) (fieldJet (G j).field (G j).function z) (0, Q) = 0 := by
    obtain ⟨p, q, h⟩ := hG j
    rw [h.function_eq, fieldJet_zero, h.fderiv_eq z _ hz, map_zero, neg_zero]
  rintro ⟨a, z⟩ hz Q
  refine (congrArg norm (h1 a z Q)).trans_le ?_
  have hz' := toSum_mem_interior.1 hz
  induction a using Fin.cases with
  | zero => exact (R.current k).isRigidGraph.isRegularChain.norm_apply_le (by simp) hz' Q
  | succ j =>
    exact (congrArg norm (h2 j z hz' Q)).trans_le (norm_zero.trans_le (by positivity))

variable [Finite ι] (N : OrbitEnds (Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G :
      Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition) T)

include hP hn hG

/-- **Complex unknowns and equations for a rigid current.** -/
theorem exists_complexBorder_cons
    (hNo : N.orbit = onSum (.refl _) (Fin.cases (R.current k).orbit fun j _ => i j))
    (hNc : N.cover = onSum (.refl _) (Fin.cases (R.current k).cover fun _ _ => 1))
    (hNp : N.phase = onSum (.refl _) (Fin.cases (R.current k).phase fun _ _ => 0))
    (hNt : N.twist = onSum (.refl _) (Fin.cases (R.current k).twist fun _ _ => 1))
    (hi : Injective i) (hr : ∀ j, (R.current k).rest (T (i j)).orbit ≠ 0) (δ : ℝ) :
    let G' : Fin (n + 1) → NormalGraph α J (leftMul (P.isLocalFrameOn 0) v) R.addition :=
      Fin.cons ((R.current k).toNormalGraph hα hJ.1 hX) G
    let A p t := complexPart (N.limit p (fun i t => R.flow i (1, t)) t) -
      (δ * N.period p) • .id ℝ ℂ
    let Ω : Set (ℝ × Y) := ⋂ i ∈ {i | 1 < (R.current k).rest (T i).orbit}, (univ ×ˢ (T i).orbit)ᶜ
    (∀ p ∈ (graphsCurve G').punctures, IsNondegeneratePotential (A p)) →
    ∃ (c : FunctionBorder Y) (κ : ℝ),
      ((∀ i, IsTestField Ω (c.unknown i)) ∧ ∀ i, IsTestField Ω (c.equation i)) ∧
      (graphsSystem G' δ 1 A (c.double (-v))).IsRegular (isSurfaceField_graphs G') κ ∧
      ∀ {σ₀ dg} {O : Type} [LinearOrder O] {rk : (graphsCurve G').Domain → O} {ν},
        AreSurfaceSigns σ₀ dg (isSurfaceField_graphs G') rk ν →
          ν (graphsSystem G' δ 1 A (c.double (-v))) = 1 := by
  intro G' A Ω hA
  let C := R.current k
  -- the surfaces of multiplicity one
  obtain ⟨m, m', f, f', hf, hf', hfp, hff⟩ := exists_injective_range_eq
    (Fin.cases True fun j => C.rest (T (i j)).orbit = 1 : Fin (n + 1) → Prop)
  have hd : Pairwise fun a b => Disjoint ((G' a).map '' (G' a).curve.interior)
      ((G' b).map '' (G' b).curve.interior) :=
    pairwise_disjoint_image (D := C) C.image_graph hG hi hr hP.isFlatBelow.disjoint
  have hGi (j : Fin n) : (G j).map '' (G j).curve.interior = univ ×ˢ (T (i j)).orbit := by
    obtain ⟨p, q, h⟩ := hG j
    exact h.image_eq
  have h1 (b : Fin (n + 1)) (hb : b ∈ range f) : (G' b).map '' (G' b).curve.interior ⊆ Ω := by
    rw [hfp] at hb
    refine subset_iInter₂ fun i' hi' => Disjoint.subset_compl_right ?_
    induction b using Fin.cases with
    | zero =>
      exact C.image_graph.symm ▸
        C.disjoint _ (Finsupp.mem_support_iff.2 (zero_lt_one.trans hi').ne')
    | succ j =>
      refine (hGi j).symm ▸ disjoint_prod.2 (.inr (disjoint_orbit hP.isFlatBelow.disjoint ?_))
      rintro rfl
      exact hi'.ne' hb
  have h2 (b : Fin (n + 1)) (hb : b ∉ range f) (z) (hz : z ∈ (G' b).curve.interior) :
      (G' b).map z ∉ Ω := by
    rw [hfp] at hb
    induction b using Fin.cases with
    | zero => exact (hb trivial).elim
    | succ j =>
      have h3 : (G j).map z ∈ univ ×ˢ (T (i j)).orbit := hGi j ▸ ⟨z, hz, rfl⟩
      exact fun h => mem_iInter₂.1 h (i j) (lt_of_le_of_ne (Nat.one_le_iff_ne_zero.2 (hr j))
        (Ne.symm hb)) h3
  have h3 (j : Fin n) : IsSolvableGraph (G j) δ := by
    obtain ⟨p, q, h⟩ := hG j
    have h4 := isNondegeneratePotential_framedLoop (T (i j)).period_pos
      (R.isNondegenerateLoop (i j) 1) one_pos 0 (u := 1) contDiff_const (fun t => rfl)
        fun t => by simp
    rw [Nat.cast_one, one_mul] at h4
    refine h.isSolvableGraph h4.1 ?_
    have hp : p ∈ (G j).curve.punctures := Finset.mem_coe.1 (h.punctures_eq ▸ .inl rfl)
    obtain ⟨h5, h6⟩ := N.limit_eq (p := (⟨j.succ, p⟩ : (graphsCurve G').Domain)) (congrFun hNo _)
      (congrFun hNc _) (congrFun hNp _) (congrFun hNt _)
    have h7 := hA (⟨j.succ, p⟩ : (graphsCurve G').Domain) (toSum_mem_punctures.2 hp)
    simp only [A, h5, h6] at h7
    exact h7
  have h4 (b : Fin (n + 1)) (hb : b ∉ range f) : IsSolvableGraph (G' b) δ := by
    rw [hfp] at hb
    induction b using Fin.cases with
    | zero => exact (hb trivial).elim
    | succ j => exact h3 j
  refine N.exists_complexBorder_of_bijective hP hα hn hJ.1 hf hf' hff hd (isOpen_iInter_orbit _)
    (fun a => h1 _ ⟨a, rfl⟩) (fun a => h2 _ (hff.le ⟨a, rfl⟩)) (fun a => h4 _ (hff.le ⟨a, rfl⟩))
      (norm_graphsTerm_cons_le hα hJ hX k hG δ) hA

end SeibergWitten.VortexSurface
