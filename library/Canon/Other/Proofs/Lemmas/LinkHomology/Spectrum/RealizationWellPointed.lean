import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimWellPointed
import Canon.Other.Proofs.LinkHomology.Spectrum.KhovanovSpectrum
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic

/-!
# The realisation of a spatial refinement is well-pointed

The cells of the homotopy colimit are cubes of times times cubes with collapsed boundary, so the
distance from the centre in the supremum norm and the stretching away from it make them radial.
-/

noncomputable section

namespace Canon.LinkHomology

open Set Topology
open scoped unitInterval

namespace SphereWedge

variable {m k : ℕ} {X : Type}

/-- The coordinates of a point of a product of two cubes, measured from the centre. -/
def centred (z : (Fin m → I) × (Fin k → I)) : (Fin m → ℝ) × (Fin k → ℝ) :=
  (fun i => 2 * (z.1 i : ℝ) - 1, fun i => 2 * (z.2 i : ℝ) - 1)

theorem abs_centred_le (u : I) : |2 * (u : ℝ) - 1| ≤ 1 :=
  abs_le.2 ⟨by linarith [u.2.1], by linarith [u.2.2]⟩

theorem abs_centred_eq_one {u : I} : |2 * (u : ℝ) - 1| = 1 ↔ u = 0 ∨ u = 1 := by
  rw [abs_eq zero_le_one]
  simp only [Subtype.ext_iff, Set.Icc.coe_zero, Set.Icc.coe_one]
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith

theorem norm_centred_le (z : (Fin m → I) × (Fin k → I)) : ‖centred z‖ ≤ 1 :=
  norm_prod_le_iff.2
    ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_centred_le (z.1 i),
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_centred_le (z.2 i)⟩

theorem norm_centred_eq_one {z : (Fin m → I) × (Fin k → I)} :
    ‖centred z‖ = 1 ↔ (∃ i, z.1 i = 0 ∨ z.1 i = 1) ∨ ∃ i, z.2 i = 0 ∨ z.2 i = 1 := by
  refine ⟨fun h => ?_, fun h => (norm_centred_le z).antisymm ?_⟩
  · by_contra hn
    simp only [← abs_centred_eq_one, not_or, not_exists] at hn
    refine h.not_lt ?_
    exact max_lt
      ((pi_norm_lt_iff one_pos).2 fun i => lt_of_le_of_ne (abs_centred_le _) (hn.1 i))
      ((pi_norm_lt_iff one_pos).2 fun i => lt_of_le_of_ne (abs_centred_le _) (hn.2 i))
  · rcases h with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rw [← abs_centred_eq_one.2 hi, ← Real.norm_eq_abs]
    · exact (norm_le_pi_norm (centred z).1 i).trans (norm_fst_le (centred z))
    · exact (norm_le_pi_norm (centred z).2 i).trans (norm_snd_le (centred z))

/-- A coordinate stretched away from the middle by a factor, which is read as at least one. -/
def stretchCoord (s : ℝ) (u : I) : I :=
  projIcc 0 1 zero_le_one (1 / 2 + max s 1 * ((u : ℝ) - 1 / 2))

theorem continuous_stretchCoord : Continuous fun p : ℝ × I => stretchCoord p.1 p.2 :=
  continuous_projIcc.comp (continuous_const.add ((continuous_fst.max continuous_const).mul
    ((continuous_subtype_val.comp continuous_snd).sub continuous_const)))

theorem stretchCoord_one (u : I) : stretchCoord 1 u = u :=
  (congrArg (projIcc 0 1 zero_le_one) (by simp)).trans (projIcc_val zero_le_one u)

theorem stretchCoord_end (s : ℝ) {u : I} (h : u = 0 ∨ u = 1) :
    stretchCoord s u = 0 ∨ stretchCoord s u = 1 := by
  rcases h with rfl | rfl
  · exact .inl (projIcc_of_le_left _ (by
      rw [Set.Icc.coe_zero]; linarith [le_max_right s 1]))
  · exact .inr (projIcc_of_right_le _ (by rw [Set.Icc.coe_one]; linarith [le_max_right s 1]))

theorem coe_stretchCoord {s : ℝ} {u : I} (hs : 1 ≤ s) (h : s * |2 * (u : ℝ) - 1| ≤ 1) :
    (stretchCoord s u : ℝ) = 1 / 2 + s * ((u : ℝ) - 1 / 2) := by
  rw [← abs_of_nonneg (zero_le_one.trans hs), ← abs_mul, abs_le] at h
  rw [stretchCoord, max_eq_left hs, projIcc_of_mem]
  constructor <;> linarith [h.1, h.2]

theorem stretchCoord_stretchCoord {s s' : ℝ} {u : I} (hs : 1 ≤ s) (hs' : 1 ≤ s')
    (h : s * |2 * (u : ℝ) - 1| ≤ 1) :
    stretchCoord s' (stretchCoord s u) = stretchCoord (s' * s) u := by
  have h1 : 1 ≤ s' * s := one_le_mul_of_one_le_of_one_le hs' hs
  refine congrArg (projIcc 0 1 zero_le_one) ?_
  rw [coe_stretchCoord hs h, max_eq_left hs', max_eq_left h1]
  ring

/-- A point of a product of two cubes stretched away from the centre. -/
def stretchCube (s : ℝ) (z : (Fin m → I) × (Fin k → I)) : (Fin m → I) × (Fin k → I) :=
  (stretchCoord s ∘ z.1, stretchCoord s ∘ z.2)

theorem centred_stretchCube {s : ℝ} {z : (Fin m → I) × (Fin k → I)} (hs : 1 ≤ s)
    (h : s * ‖centred z‖ ≤ 1) : centred (stretchCube s z) = s • centred z := by
  have h' : ∀ v : ℝ, |v| ≤ ‖centred z‖ → s * |v| ≤ 1 := fun v hv =>
    (mul_le_mul_of_nonneg_left hv (zero_le_one.trans hs)).trans h
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [centred, stretchCube, Function.comp_apply, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
  · rw [coe_stretchCoord hs (h' _ ((Real.norm_eq_abs _).ge.trans
      ((norm_le_pi_norm (centred z).1 i).trans (norm_fst_le (centred z)))))]
    ring
  · rw [coe_stretchCoord hs (h' _ ((Real.norm_eq_abs _).ge.trans
      ((norm_le_pi_norm (centred z).2 i).trans (norm_snd_le (centred z)))))]
    ring

/-- A family of maps on a wedge of spheres is continuous if it is so on each cube and at the base
point. -/
theorem continuous_family {T Y : Type} [TopologicalSpace T] [LocallyCompactSpace T]
    [TopologicalSpace Y] (g : T × SphereWedge k X → Y)
    (h : ∀ x, Continuous fun q : T × (Fin k → I) => g (q.1, mk x q.2))
    (hb : Continuous fun τ : T => g (τ, base)) : Continuous g := by
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  have hcomp : (fun q : T × ((Σ _ : X, Fin k → I) ⊕ PUnit.{1}) => g (q.1, Quot.mk _ q.2)) =
      Sum.elim ((fun w : Σ _ : X, (Fin k → I) × T => g (w.2.2, mk w.1 w.2.1)) ∘
          Homeomorph.sigmaProdDistrib ∘ Homeomorph.prodComm T _)
        (fun p : T × PUnit.{1} => g (p.1, base)) ∘ Homeomorph.prodSumDistrib := by
    funext ⟨τ, z⟩
    rcases z with z | z <;> rfl
  refine Continuous.congr ?_ fun q => (congrFun hcomp q).symm
  refine Continuous.comp ?_ (Homeomorph.continuous _)
  refine continuous_sumElim.2 ⟨?_, hb.comp continuous_fst⟩
  refine Continuous.comp ?_ ((Homeomorph.continuous _).comp (Homeomorph.continuous _))
  exact continuous_sigma fun x => (h x).comp (continuous_snd.prodMk continuous_fst)

/-- The distance from the centre on the product of a cube with a wedge of spheres. -/
def radius : C((Fin m → I) × SphereWedge k X, ℝ) :=
  ⟨fun z => Quot.lift (Sum.elim (fun a => ‖centred (z.1, a.2)‖) fun _ => 1)
      (by rintro _ _ ⟨a, rfl, rfl, ha⟩; exact norm_centred_eq_one.2 (.inr ha)) z.2,
    continuous_family (T := Fin m → I) _ (fun x => by
      show Continuous fun q : (Fin m → I) × (Fin k → I) => ‖centred q‖
      unfold centred; fun_prop) continuous_const⟩

/-- The stretching away from the centre on the product of a cube with a wedge of spheres. -/
def stretch : C(ℝ × ((Fin m → I) × SphereWedge k X), (Fin m → I) × SphereWedge k X) :=
  ⟨fun p => (stretchCoord p.1 ∘ p.2.1,
      Quot.lift (Sum.elim (fun a => mk a.1 (stretchCoord p.1 ∘ a.2)) fun _ => base)
        (by
          rintro _ _ ⟨a, rfl, rfl, i, hi⟩
          exact mk_eq_base ⟨i, stretchCoord_end p.1 hi⟩) p.2.2), by
    refine (continuous_pi fun i => continuous_stretchCoord.comp (continuous_fst.prodMk
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))).prodMk ?_
    exact (continuous_family (T := ℝ) (fun q : ℝ × SphereWedge k X =>
      Quot.lift (Sum.elim (fun a => mk a.1 (stretchCoord q.1 ∘ a.2)) fun _ => base) (by
          rintro _ _ ⟨a, rfl, rfl, i, hi⟩
          exact mk_eq_base ⟨i, stretchCoord_end q.1 hi⟩) q.2)
      (fun x => (continuous_mk x).comp (continuous_pi fun i => continuous_stretchCoord.comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))))
      continuous_const).comp
      (by fun_prop : Continuous fun p : ℝ × ((Fin m → I) × SphereWedge k X) => (p.1, p.2.2))⟩

theorem radius_le_one (z : (Fin m → I) × SphereWedge k X) : radius z ≤ 1 := by
  obtain ⟨t, q⟩ := z
  induction q using Quot.ind with
  | mk w =>
    rcases w with a | u
    · exact norm_centred_le _
    · exact le_rfl

theorem radius_nonneg (z : (Fin m → I) × SphereWedge k X) : 0 ≤ radius z := by
  obtain ⟨t, q⟩ := z
  induction q using Quot.ind with
  | mk w =>
    rcases w with a | u
    · exact norm_nonneg (centred (t, a.2))
    · exact zero_le_one

theorem radius_eq_one_iff (z : (Fin m → I) × SphereWedge k X) :
    radius z = 1 ↔ (∃ i, z.1 i = 0 ∨ z.1 i = 1) ∨ z.2 = base := by
  obtain ⟨t, q⟩ := z
  induction q using Quot.ind with
  | mk w =>
    rcases w with ⟨x, p⟩ | u
    · refine ⟨fun h => (norm_centred_eq_one.1 h).imp_right fun hp => mk_eq_base hp, ?_⟩
      rintro (h | h)
      · exact norm_centred_eq_one.2 (.inl h)
      · show radius (t, mk x p) = 1
        rw [show mk x p = base from h]
        rfl
    · exact iff_of_true rfl (.inr rfl)

theorem isClosed_base : IsClosed ({base} : Set (SphereWedge k X)) := by
  have h : ({base} : Set (SphereWedge k X)) =
      (fun q => radius (m := 0) (Fin.elim0, q)) ⁻¹' {1} := by
    ext q
    refine ⟨fun h => (radius_eq_one_iff _).2 (.inr h), fun h => ?_⟩
    exact ((radius_eq_one_iff _).1 h).elim (fun ⟨i, _⟩ => i.elim0) id
  rw [h]
  exact isClosed_singleton.preimage (radius.continuous.comp (Continuous.prodMk_right _))

theorem stretch_one (z : (Fin m → I) × SphereWedge k X) : stretch (1, z) = z := by
  obtain ⟨t, q⟩ := z
  refine Prod.ext (funext fun i => stretchCoord_one _) ?_
  induction q using Quot.ind with
  | mk w =>
    rcases w with a | u
    · exact congrArg (mk a.1) (funext fun i => stretchCoord_one _)
    · rfl

theorem radius_stretch (z : (Fin m → I) × SphereWedge k X) {s : ℝ} (hs : 1 ≤ s)
    (h : s * radius z ≤ 1) : radius (stretch (s, z)) = s * radius z := by
  obtain ⟨t, q⟩ := z
  induction q using Quot.ind with
  | mk w =>
    rcases w with a | u
    · show ‖centred (stretchCube s (t, a.2))‖ = s * ‖centred (t, a.2)‖
      rw [centred_stretchCube hs h, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hs)]
    · exact le_antisymm (le_mul_of_one_le_left zero_le_one hs) h

theorem stretch_stretch (z : (Fin m → I) × SphereWedge k X) {s s' : ℝ} (hs : 1 ≤ s)
    (hs' : 1 ≤ s') (h : s * radius z ≤ 1) : stretch (s', stretch (s, z)) = stretch (s' * s, z) := by
  obtain ⟨t, q⟩ := z
  induction q using Quot.ind with
  | mk w =>
    rcases w with ⟨x, p⟩ | u
    · have h' : ∀ u : I, |2 * (u : ℝ) - 1| ≤ ‖centred (t, p)‖ →
          stretchCoord s' (stretchCoord s u) = stretchCoord (s' * s) u := fun u hu =>
        stretchCoord_stretchCoord hs hs'
          ((mul_le_mul_of_nonneg_left hu (zero_le_one.trans hs)).trans h)
      refine Prod.ext (funext fun i => h' _ ((Real.norm_eq_abs _).ge.trans
          ((norm_le_pi_norm (centred (t, p)).1 i).trans (norm_fst_le (centred (t, p))))))
        (congrArg (mk x) (funext fun i => h' _ ((Real.norm_eq_abs _).ge.trans
          ((norm_le_pi_norm (centred (t, p)).2 i).trans (norm_snd_le (centred (t, p)))))))
    · obtain rfl : s = 1 := le_antisymm (by simpa [radius] using h) hs
      rw [stretch_one, mul_one]

end SphereWedge

instance {n : ℕ} : Finite (CubePlus n) :=
  inferInstanceAs (Finite (Option (CubeVertex n)))

namespace SpatialRefinement

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The cells of the extended diagram of a spatial refinement are radial. -/
def radialCells : HomotopyCoherentDiagram.RadialCells r.diagram where
  radius
    | ⟨some _, _, _⟩ => SphereWedge.radius
    | ⟨none, _, _⟩ => .const _ 1
  stretch
    | ⟨some _, _, _⟩ => SphereWedge.stretch
    | ⟨none, _, _⟩ => ⟨Prod.snd, continuous_snd⟩
  isClosed_base
    | some _ => SphereWedge.isClosed_base
    | none => by
      show IsClosed ({PUnit.unit} : Set PUnit.{1})
      exact isClosed_discrete _
  radius_nonneg
    | ⟨some _, _, _⟩, z => SphereWedge.radius_nonneg z
    | ⟨none, _, _⟩, _ => zero_le_one
  radius_le_one
    | ⟨some _, _, _⟩, z => SphereWedge.radius_le_one z
    | ⟨none, _, _⟩, _ => le_rfl
  radius_eq_one_iff
    | ⟨some _, _, _⟩, z => SphereWedge.radius_eq_one_iff z
    | ⟨none, _, _⟩, _ => iff_of_true rfl (.inr rfl)
  stretch_one
    | ⟨some _, _, _⟩, z => SphereWedge.stretch_one z
    | ⟨none, _, _⟩, _ => rfl
  radius_stretch
    | ⟨some _, _, _⟩, z, _, hs, h => SphereWedge.radius_stretch z hs h
    | ⟨none, _, _⟩, _, _, hs, h => le_antisymm (le_mul_of_one_le_left zero_le_one hs) h
  stretch_stretch
    | ⟨some _, _, _⟩, z, _, _, hs, hs', h => SphereWedge.stretch_stretch z hs hs' h
    | ⟨none, _, _⟩, _, _, _, _, _, _ => rfl

/-- The realisation of a spatial refinement is well-pointed. -/
theorem isWellPointed_realization :
    ModTwoCochain.IsWellPointed r.Realization (Realization.basePoint r) :=
  r.radialCells.isWellPointed

end SpatialRefinement

/-- The space of a Khovanov spectrum is well-pointed. -/
theorem isWellPointed_khovanovSpectrum {D : LinkDiagram} {J : Set ℤ}
    {F : BurnsideCubeFunctor D.numCrossings} {P : Bool}
    (hF : IsKhovanovFunctor D J F P) {k : ℕ} (r : SpatialRefinement F k) :
    ModTwoCochain.IsWellPointed (khovanovSpectrum hF r).space (khovanovSpectrum hF r).base :=
  r.isWellPointed_realization

end Canon.LinkHomology

end
