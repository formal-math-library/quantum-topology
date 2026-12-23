import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.BandCurve
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.Fibre
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Meridians.ShellHom
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandRelation
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard

/-!
# Cut systems of a surface in a shell that are null below

Let a map of a closed oriented surface to the shell of a thickened graph be bijective on
fundamental groups, the shell cut along `g` edges be path connected and the genus of the surface be
at most `g`, as it is when the cut shell has a hole model. Some `g` of the slice circles then have
a connected complement, so the genus is `g`; each lies in a tube and so is null below height one.

## Main results

* `Canon.GraphThickening.exists_cutSystem`, `Canon.GraphThickening.homTwoCard_eq_of_holeModel`
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold Real unitInterval
open Path.Homotopic.Quotient renaming mk → cls

namespace Canon

/-- A change of base point keeps the turns. -/
theorem circleDegreeHom_changeBase {X : Type*} [TopologicalSpace X] (f : C(X, Circle)) {x y : X}
    (q : Path x y) (a : FundamentalGroup X x) :
    circleDegreeHom f y (FundamentalGroup.fundamentalGroupMulEquivOfPath q a) =
      circleDegreeHom f x a := by
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, FundamentalGroup.fromPath (.mk p) = a := Quotient.exists_rep a
  obtain ⟨L, k, hL, hk⟩ := exists_loop_lift f p
  obtain ⟨a₀, ha₀⟩ := Circle.exp_surjective (f x)
  have hq : ∃ r, HasTurn f q r := by
    let γ : C(I, Circle) := f.comp q.toContinuousMap
    have h0 : γ 0 = Circle.exp a₀ := (congrArg f q.source).trans ha₀.symm
    let Lq := Circle.isCoveringMap_exp.liftPath γ a₀ h0
    exact ⟨(Lq 1 - Lq 0) / (2 * π), Lq 0, Lq 1, ⟨Lq, rfl, rfl⟩,
      fun s => congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ a₀ h0) s,
      (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm⟩
  obtain ⟨r, hr⟩ := hq
  have hp : HasTurn f p k := ⟨L 0, L 1, ⟨L, rfl, rfl⟩, hL, hk⟩
  rw [show FundamentalGroup.fundamentalGroupMulEquivOfPath q (FundamentalGroup.fromPath (cls p)) =
      FundamentalGroup.fromPath (cls (q.symm.trans (p.trans q))) by
    change (cls q).symm.trans ((cls p).trans (cls q)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans], circleDegreeHom_of_lift f L hL hk]
  refine HasTurn.circleDegreeHom_eq ?_
  have h := hr.symm.trans (hp.trans hr)
  rwa [show -r + ((k : ℝ) + r) = k by ring] at h

/-- A connected complement of the cores of bands bounds their number by the genus. -/
theorem exists_homTwoCard_eq_of_isConnected_coreCompl {S : ClosedOrientedManifold 2}
    [ConnectedSpace S.carrier] {k : ℕ} {e : Fin k → ℝ × ℝ → S.carrier}
    (he : ∀ i, IsAnnularBand (𝓡 2) (e i)) (hd : Pairwise (Disjoint on fun i => range (e i)))
    (hc : IsConnected (coreCompl e)) :
    ∃ m, k ≤ m ∧ homTwoCard S.carrier = 2 ^ (2 * m) := by
  obtain ⟨C⟩ := nonempty_bandCapping e he hd
  have := C.connectedSpace hc
  obtain ⟨m, D, -⟩ := StandardSurface.exists_diffeomorph_standardSurface S
  obtain ⟨h, D', -⟩ := StandardSurface.exists_diffeomorph_standardSurface C.surface
  have hS := (StandardSurface.hasEulerChar_surface m).of_homeomorph D.toHomeomorph.symm
  have := (C.hasEulerChar _ hS).unique
    ((StandardSurface.hasEulerChar_surface h).of_homeomorph D'.toHomeomorph.symm)
  exact ⟨m, by omega,
    (homTwoCard_congr D.toHomeomorph).trans (StandardSurface.homTwoCard_surface m)⟩

namespace GraphThickening

variable {X : Type} [TopologicalSpace X] {T : GraphThickening X} {E : Finset (Fin T.edgeCount)}
  {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]

/-- A surface with the group of the shell has at most `2 ^ (2 g)` homomorphisms to the group of two
elements. -/
theorem homTwoCard_le
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (p : C(S.carrier, T.shell)) (hp : ∀ x, Bijective (FundamentalGroup.map p x)) :
    homTwoCard S.carrier ≤ 2 ^ (2 * E.card) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let s₀ : S.carrier := Classical.arbitrary _
  obtain ⟨v, hv, -⟩ := exists_shellHom_coords hmodel (p s₀) (A := Multiplicative (ZMod 2))
    (by decide)
  let e : FundamentalGroup S.carrier s₀ ≃* FundamentalGroup T.shell (p s₀) :=
    MulEquiv.ofBijective _ (hp s₀)
  let pull : (FundamentalGroup S.carrier s₀ →* Multiplicative (ZMod 2)) →
      (E → Multiplicative (ZMod 2)) × (E → Multiplicative (ZMod 2)) :=
    fun ψ => v (ψ.comp e.symm.toMonoidHom)
  have hinj : Injective pull := fun ψ ψ' h => MonoidHom.ext fun a => by
    simpa using DFunLike.congr_fun (hv h) (e a)
  rw [homTwoCard_eq s₀]
  refine (Nat.card_le_card_of_injective pull hinj).trans (le_of_eq ?_)
  simp [Nat.card_eq_fintype_card, two_mul, pow_add]

omit [ConnectedSpace S.carrier] in
/-- The degrees of a map over the crossings of the cut edges are dual to some loops. -/
theorem exists_dual_loops (hconn : IsPathConnected (T.cutShell (E : Set (Fin T.edgeCount))))
    (p : C(S.carrier, T.shell)) {s₀ : S.carrier}
    (hp : Bijective (FundamentalGroup.map p s₀)) :
    ∃ a : E → FundamentalGroup S.carrier s₀, ∀ i j : E,
      circleDegreeHom (crossingAlong p j.1) s₀ (a i) =
        Multiplicative.ofAdd (if i = j then 1 else 0 : ℤ) := by
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨d, hd, -⟩ := exists_generators_shell hconn ⟨x₀, hx₀⟩
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_shell hconn)
  set f := FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (⟨x₀, hx₀.1⟩ : T.shell) (p s₀))
  choose a ha using fun i => hp.2 (f (d i))
  refine ⟨a, fun i j => ?_⟩
  have hcomp : crossingAlong p j.1 = (T.shellCrossing j.1).comp p := rfl
  obtain ⟨γ, hγ⟩ : ∃ γ : Path s₀ s₀, FundamentalGroup.fromPath (cls γ) = a i :=
    Quotient.exists_rep (a i)
  obtain ⟨L, k, hL, hk⟩ := exists_loop_lift (crossingAlong p j.1) γ
  rw [← hγ, circleDegreeHom_of_lift _ L hL hk, ← hd i j,
    ← circleDegreeHom_changeBase (T.shellCrossing j.1)
      (PathConnectedSpace.somePath (⟨x₀, hx₀.1⟩ : T.shell) (p s₀)), ← ha i, ← hγ]
  exact (circleDegreeHom_of_lift (T.shellCrossing j.1) L (p := γ.map p.continuous) hL hk).symm

/-- A cut system of the surface by slice circles. -/
theorem SliceCircles.exists_cutSystem {p : C(S.carrier, T.shell)} (C : SliceCircles p E)
    (hconn : IsPathConnected (T.cutShell (E : Set (Fin T.edgeCount))))
    (hp : ∀ x, Bijective (FundamentalGroup.map p x))
    (hS : homTwoCard S.carrier ≤ 2 ^ (2 * E.card)) :
    homTwoCard S.carrier = 2 ^ (2 * E.card) ∧
      ∃ u : Fin E.card → Fin C.count, Injective u ∧
        IsConnected (coreCompl fun k => C.band (u k)) := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S.carrier
  let s₀ : S.carrier := Classical.arbitrary _
  obtain ⟨s, hs, hspan⟩ := exists_isConnected_subfamily C.isAnnularBand C.disjoint s₀
  obtain ⟨a, ha⟩ := exists_dual_loops hconn p (hp s₀)
  -- the crossings are independent and in the span of the chosen bands
  set χ : E → FundamentalGroup S.carrier s₀ → ℤ := fun i x =>
    Multiplicative.toAdd (circleDegreeHom (crossingAlong p i.1) s₀ x)
  have hli : LinearIndependent ℤ χ := by
    refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
    have := congrFun hc (a i)
    simpa [χ, ha, Finset.sum_apply] using this
  set w : Finset (FundamentalGroup S.carrier s₀ → ℤ) :=
    s.image fun c => bandDegree (C.isAnnularBand c) s₀
  have hsub : range χ ⊆ (Submodule.span ℤ (w : Set (FundamentalGroup S.carrier s₀ → ℤ)) :
      Set (FundamentalGroup S.carrier s₀ → ℤ)) := by
    rintro _ ⟨i, rfl⟩
    have hχ : χ i = ∑ c ∈ Finset.univ.filter (fun c => C.label c = i),
        bandDegree (C.isAnnularBand c) s₀ := funext fun x => by
      simp [χ, C.degree, toAdd_prod, bandDegree]
    rw [hχ, SetLike.mem_coe]
    refine Submodule.sum_mem _ fun c _ => ?_
    have h := hspan c
    rwa [show (range fun i : s => bandDegree (C.isAnnularBand i.1) s₀) =
      (w : Set (FundamentalGroup S.carrier s₀ → ℤ)) by
        ext; simp only [w, Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe,
          Subtype.exists]
        exact ⟨fun ⟨a, ha, e⟩ => ⟨a, ha, e⟩, fun ⟨a, ha, e⟩ => ⟨a, ha, e⟩⟩] at h
  have hle : E.card ≤ s.card := by
    have h1 := linearIndependent_le_span_aux' χ hli (w : Set (FundamentalGroup S.carrier s₀ → ℤ))
      hsub
    simpa using (Fintype.card_coe E).symm.le.trans (h1.trans (by
      simpa using (Fintype.card_coe w).le.trans Finset.card_image_le))
  let u : Fin s.card → Fin C.count := fun k => (s.equivFin.symm k).1
  have hu : Injective u := Subtype.val_injective.comp s.equivFin.symm.injective
  have huc : IsConnected (coreCompl fun k => C.band (u k)) := by
    convert hs using 1
    ext y
    simp only [coreCompl, mem_ofPred_eq]
    exact ⟨fun h i => by simpa [u] using h (s.equivFin i), fun h k => h (s.equivFin.symm k)⟩
  obtain ⟨m, hkm, hm⟩ := exists_homTwoCard_eq_of_isConnected_coreCompl
    (e := fun k => C.band (u k)) (fun k => C.isAnnularBand _)
    (fun k l h => C.disjoint (hu.ne h)) huc
  have hmg : m ≤ E.card := by
    have := (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (hm ▸ hS)
    omega
  obtain rfl : m = E.card := by omega
  have hcard : E.card = s.card := by omega
  exact ⟨hm, fun k => u (k.cast hcard), hu.comp (Fin.cast_injective _), by
    convert huc using 1
    ext y
    simp only [coreCompl, mem_ofPred_eq]
    exact ⟨fun h k => by simpa using h (k.cast hcard.symm), fun h k => h _⟩⟩

omit [ConnectedSpace S.carrier] in
/-- The core of a band in a tube is null below height one. -/
theorem SliceCircles.exists_nullhomotopic_core {p : C(S.carrier, T.shell)} (C : SliceCircles p E)
    (c : Fin C.count) :
    ∃ R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S.carrier),
      (∀ x, R ⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ = C.band c (x, 0)) ∧
      ((setInclusion T.shell_subset_height).comp (p.comp R)).Nullhomotopic := by
  obtain ⟨R, hR⟩ := Chartwise.exists_coreCircle (C.isAnnularBand c)
  refine ⟨R, hR, ?_⟩
  set Q := (T.tube (C.label c).1)
  have hmem : ∀ v, ((p (R v) : X)) ∈ Q.target := fun v => by
    obtain ⟨t, ht⟩ : ∃ t, turnPolar (t, 1) = (v : EuclideanSpace ℝ (Fin 2)) :=
      ⟨_, by have h := turnPolar_arg v.1; rwa [mem_sphere_zero_iff_norm.1 v.2] at h⟩
    rw [show v = ⟨turnPolar (t, 1), turnPolar_one_mem_sphere t⟩ from Subtype.ext ht.symm, hR]
    exact C.mem_target c _
  let z₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (0, 1 / 2)
  have hz₀ : z₀ ∈ Q.source := mem_tube_source_iff.2 ⟨by simp [z₀], by norm_num [z₀]⟩
  have hseg : ∀ (w : I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      (1 - (w.1 : ℝ)) • Q.symm (p (R w.2) : X) + (w.1 : ℝ) • z₀ ∈ Q.source := fun w => by
    rw [T.source_tube]
    exact ((convex_ball 0 1).prod (convex_Ioo 0 1)) (T.source_tube _ ▸ Q.map_target (hmem w.2))
      (T.source_tube _ ▸ hz₀) (sub_nonneg.2 w.1.2.2) w.1.2.1 (by ring)
  have hlt : ∀ {w}, w ∈ Q.source → T.height (Q w) < 1 := fun hw =>
    height_lt_one (Q.map_source hw)
  refine ⟨⟨Q z₀, hlt hz₀⟩, ⟨{
    toFun := fun w => ⟨Q ((1 - (w.1 : ℝ)) • Q.symm (p (R w.2) : X) + (w.1 : ℝ) • z₀),
      hlt (hseg w)⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Q.continuousOn.comp_continuous ?_ hseg) _
      refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (Q.continuousOn_symm.comp_continuous ?_ fun w => hmem w.2)).add
        ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
      exact continuous_subtype_val.comp (p.continuous.comp (R.continuous.comp continuous_snd))
    map_zero_left := fun v => Subtype.ext (by
      change Q ((1 - ((0 : I) : ℝ)) • Q.symm (p (R v) : X) + ((0 : I) : ℝ) • z₀) = (p (R v) : X)
      simp [Q.right_inv (hmem v)])
    map_one_left := fun v => Subtype.ext (by
      change Q ((1 - ((1 : I) : ℝ)) • Q.symm (p (R v) : X) + ((1 : I) : ℝ) • z₀) = Q z₀
      simp) }⟩⟩

/-- A cut system of a surface in a shell that is null below height one, given that the surface
has no more homomorphisms to the group of two elements than such a system allows. -/
theorem exists_cutSystem (hconn : IsPathConnected (T.cutShell (E : Set (Fin T.edgeCount))))
    (p : C(S.carrier, T.shell)) (hp : ∀ x, Bijective (FundamentalGroup.map p x))
    (hS : homTwoCard S.carrier ≤ 2 ^ (2 * E.card)) :
    homTwoCard S.carrier = 2 ^ (2 * E.card) ∧
    ∃ b : Fin E.card → ℝ × ℝ → S.carrier, (∀ i, IsAnnularBand (𝓡 2) (b i)) ∧
      Pairwise (Disjoint on fun i => range (b i)) ∧ IsConnected (coreCompl b) ∧
      ∀ i, ∃ R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S.carrier),
        (∀ x, R ⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ = b i (x, 0)) ∧
        ((setInclusion T.shell_subset_height).comp (p.comp R)).Nullhomotopic := by
  obtain ⟨C⟩ := nonempty_sliceCircles p E
  obtain ⟨hS, u, hu, hc⟩ := C.exists_cutSystem hconn hp hS
  exact ⟨hS, fun k => C.band (u k), fun k => C.isAnnularBand _,
    fun k l h => C.disjoint (hu.ne h), hc, fun k => C.exists_nullhomotopic_core _⟩

/-- The genus of a surface with the group of a shell that has a hole model. -/
theorem homTwoCard_eq_of_holeModel
    (hmodel : T.HasHoleModel (T.cutShell (E : Set (Fin T.edgeCount))) fun e => e.1 ∈ E)
    (p : C(S.carrier, T.shell)) (hp : ∀ x, Bijective (FundamentalGroup.map p x)) :
    homTwoCard S.carrier = 2 ^ (2 * E.card) :=
  (exists_cutSystem hmodel.1 p hp (homTwoCard_le hmodel p hp)).1

end GraphThickening

end Canon
