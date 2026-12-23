import Canon.Lemmas.StableHomotopy.SignThom.Basic
import Canon.Lemmas.StableHomotopy.SignThom.Complement
import Canon.Lemmas.StableHomotopy.ThomExhaustion
import Canon.Lemmas.Topology.RealInfinityIncl
import Canon.Lemmas.Topology.UnitVectorCover

/-!
# The equivariant Thom spectrum of `1 - σ`

The map `BO(1) → BO` that takes a line to its complement classifies the virtual bundle `1 - L` of
the tautological line bundle `L`, and the unit vectors form the double cover of `BO(1) = Bℤ/2` that
turns `L` into the sign representation `σ`. The equivariant Thom spectrum of this map and this cover
is that of the tangent bundles of the spheres: over the points of the sphere `S^n` the complement of
the line is the tangent space, and the path in `BO` can be taken constant.

## Main statements

* `GSpectrum.borelWeakEquivalences_signThomMap`
* `GSpectrum.nonempty_iso_signThom_equivariantThomSpectrum`
-/

open CategoryTheory Topology Grassmannian RealInfinity Set Matrix VirtualBundleTower MulOpposite
open scoped RealInfinity unitInterval

noncomputable section

namespace GSpectrum

namespace SignThom

variable {n : ℕ}

theorem ne_zero_of_dotProduct_eq_one {y : Fin (n + 1) → ℝ} (hy : y ⬝ᵥ y = 1) : y ≠ 0 := by
  rintro rfl
  simp at hy

/-- The unit vector of `ℝ^∞` with the coordinates of `y` in the opposite order. -/
def unitVector (y : {y : Fin (n + 1) → ℝ // y ⬝ᵥ y = 1}) : BO.UnitVector :=
  ⟨RealInfty.incl (n + 1) (y.1 ∘ Fin.rev), by
    rw [RealInfty.form_incl_incl]
    exact (Equiv.sum_comp Fin.revPerm fun i => y.1 i * y.1 i).trans y.2⟩

/-- The point over the sphere `S^n` with a constant path. -/
def pullbackPoint (y : {y : Fin (n + 1) → ℝ // y ⬝ᵥ y = 1}) :
    PrincipalPullback lineComplement BO.unitVectors n :=
  .mk (unitVector y) (.const I (lineComplement (unitVector y).line))
    (hyperplane ⟨y.1, ne_zero_of_dotProduct_eq_one y.2⟩) rfl (lineComplement_eq _ rfl)

theorem continuous_unitVector : Continuous (unitVector (n := n)) :=
  Continuous.subtype_mk ((RealInfty.continuous_inclusion _).comp
    (continuous_pi fun i => (continuous_apply (Fin.rev i)).comp continuous_subtype_val)) _

theorem continuous_pullbackPoint : Continuous (pullbackPoint (n := n)) := by
  have hl := BO.UnitVector.continuous_line.comp (continuous_unitVector (n := n))
  exact Continuous.subtype_mk ((Continuous.subtype_mk ((ContinuousMap.continuous_const'.comp
    (lineComplement.continuous.comp hl)).prodMk (hl.prodMk (continuous_hyperplane.comp
      (continuous_subtype_val.subtype_mk _)))) _).prodMk continuous_unitVector) _

theorem incl_norm_le_iff {v : Fin (n + 1) → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    supNorm (RealInfty.incl (n + 1) v) ≤ r ↔ ∀ i, |v i| ≤ r := by
  refine supNorm_le_iff.trans ⟨fun h i => ?_, fun h i => ?_⟩
  · rw [← RealInfty.incl_apply_val v i]
    exact h i
  · by_cases hi : i < n + 1
    · exact (RealInfty.incl_apply_val v ⟨i, hi⟩).symm ▸ h ⟨i, hi⟩
    · rw [show RealInfty.incl (n + 1) v i = 0 from RealInfty.incl_apply_eq_zero v (not_lt.1 hi),
        abs_zero]
      exact hr

/-- The vector of `ℝ^∞` over the homotopy pullback given by a tangent vector of the sphere. -/
def toDisc (q : Disc n) : disc lineComplement BO.unitVectors n :=
  ⟨(pullbackPoint ⟨q.1.1, q.2.1⟩, RealInfty.incl (n + 1) q.1.2),
    Submodule.mem_map_of_mem (LinearMap.mem_ker.2 q.2.2.1),
    supNorm_le_iff.1 ((incl_norm_le_iff zero_le_one).2 q.2.2.2)⟩

theorem continuous_toDisc : Continuous (toDisc (n := n)) := by
  have h : Continuous fun q : Disc n => q.1 := continuous_subtype_val
  exact Continuous.subtype_mk ((continuous_pullbackPoint.comp (h.fst.subtype_mk _)).prodMk
    ((RealInfty.continuous_inclusion _).comp h.snd)) _

/-- The map of Thom spaces from that of the tangent bundle of the sphere. -/
def toThom (n : ℕ) : C(Space n, ThomSpaceAt lineComplement BO.unitVectors n) where
  toFun := lift (fun q => thomMk (toDisc q)) thomBase fun q ⟨i, hi⟩ =>
    thomMk_eq_thomBase_iff.2 ((supNorm_eq_one_iff _).2
      ⟨i, (congrArg abs (RealInfty.incl_apply_val q.1.2 i)).trans hi⟩)
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_quot_mk.comp (continuous_inl.comp continuous_toDisc), continuous_const⟩)

theorem stabilise_pullbackPoint (y : {y : Fin (n + 1) → ℝ // y ⬝ᵥ y = 1}) :
    stabilise (pullbackPoint y) = pullbackPoint ⟨vecCons 0 y.1, by simpa using y.2⟩ := by
  have h : unitVector y = unitVector ⟨vecCons 0 y.1, by simpa using y.2⟩ :=
    Subtype.ext (RealInfinity.ext' fun i => by
      change RealInfty.incl _ _ i = RealInfty.incl _ _ i
      by_cases hi : i < n + 1
      · have h₁ := RealInfty.incl_apply_val (y.1 ∘ Fin.rev) ⟨i, hi⟩
        have h₂ := RealInfty.incl_apply_val (vecCons 0 y.1 ∘ Fin.rev) (Fin.castSucc ⟨i, hi⟩)
        rw [Function.comp_apply, Fin.rev_castSucc, cons_val_succ] at h₂
        exact h₁.trans h₂.symm
      · refine (RealInfty.incl_apply_eq_zero _ (not_lt.1 hi)).trans ?_
        by_cases hi' : i < n + 1 + 1
        · obtain rfl : i = n + 1 := by omega
          have h₂ := RealInfty.incl_apply_val (vecCons 0 y.1 ∘ Fin.rev) (Fin.last (n + 1))
          rw [Function.comp_apply, Fin.rev_last, cons_val_zero] at h₂
          exact h₂.symm
        · exact (RealInfty.incl_apply_eq_zero _ (not_lt.1 hi')).symm)
  exact PrincipalPullback.ext h (congrArg (fun x : BO.UnitVector =>
    ContinuousMap.const I (lineComplement x.line)) h) (stabilize_hyperplane _)

theorem translate_pullbackPoint (g : ℤˣ) (y : {y : Fin (n + 1) → ℝ // y ⬝ᵥ y = 1})
    (h : (((g : ℤ) : ℝ) • y.1) ⬝ᵥ (((g : ℤ) : ℝ) • y.1) = 1) :
    VirtualBundleTower.translate g (pullbackPoint y) = pullbackPoint ⟨((g : ℤ) : ℝ) • y.1, h⟩ := by
  have hx : op g⁻¹ • unitVector y = unitVector ⟨((g : ℤ) : ℝ) • y.1, h⟩ := Subtype.ext <| by
    change (((g⁻¹ : ℤˣ) : ℤ) : ℝ) • RealInfty.incl (n + 1) (y.1 ∘ Fin.rev) = _
    rw [Int.units_inv_eq_self, ← map_smul]
    rfl
  refine PrincipalPullback.ext hx (congrArg (fun L => ContinuousMap.const I (lineComplement L))
    ((BO.unitVectors.proj_smul _ _).symm.trans (congrArg BO.UnitVector.line hx))) ?_
  refine Subtype.ext (congrArg (Submodule.map _) (Submodule.ext fun v => ?_))
  change y.1 ⬝ᵥ v = 0 ↔ (((g : ℤ) : ℝ) • y.1) ⬝ᵥ v = 0
  rcases Int.units_eq_one_or g with rfl | rfl <;> simp

theorem joinVector_incl (t : I) (v : Fin (n + 1) → ℝ) :
    joinVector t (RealInfty.incl (n + 1) v) =
      RealInfty.incl (n + 1 + 1) (vecCons (2 * (t : ℝ) - 1) v) := RealInfinity.ext' fun i => by
  rcases i with _ | i
  · exact (joinVector_zero _ _).trans
      (RealInfty.incl_apply_val (vecCons (2 * (t : ℝ) - 1) v) 0).symm
  · refine (joinVector_succ _ _ _).trans ?_
    by_cases hi : i < n + 1
    · exact (RealInfty.incl_apply_val v ⟨i, hi⟩).trans
        (RealInfty.incl_apply_val (vecCons (2 * (t : ℝ) - 1) v) (Fin.succ ⟨i, hi⟩)).symm
    · exact (RealInfty.incl_apply_eq_zero _ (not_lt.1 hi)).trans
        (RealInfty.incl_apply_eq_zero _ (by omega)).symm

theorem toDisc_join (t : I) (q : Disc n) :
    toDisc (join t q) = ⟨(stabilise (toDisc q).1.1, joinVector t (toDisc q).1.2),
      joinVector_mem_disc t (toDisc q)⟩ := by
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact (stabilise_pullbackPoint ⟨q.1.1, q.2.1⟩).symm
  · exact (joinVector_incl t q.1.2).symm

theorem toThom_structMap (n : ℕ) (t : I) (x : Space n) :
    toThom (n + 1) (SignThom.structMap n (t, x)) =
      thomStructMap lineComplement BO.unitVectors n (t, toThom n x) := by
  induction x using SignThom.induction with
  | hq q => exact congrArg thomMk (toDisc_join t q)
  | hb => rfl

theorem toDisc_translate (g : ℤˣ) (q : Disc n) :
    toDisc (SignThom.translate g q) =
      ⟨(VirtualBundleTower.translate g (toDisc q).1.1, (toDisc q).1.2), (toDisc q).2⟩ := by
  refine Subtype.ext (Prod.ext ?_ rfl)
  exact (translate_pullbackPoint g ⟨q.1.1, q.2.1⟩ (SignThom.translate g q).2.1).symm

theorem toThom_act (n : ℕ) (g : ℤˣ) (x : Space n) :
    toThom n (SignThom.act n g x) =
      thomTranslate lineComplement BO.unitVectors n g (toThom n x) := by
  induction x using SignThom.induction with
  | hq q => exact congrArg thomMk (toDisc_translate g q)
  | hb => rfl

instance : CompactSpace (Disc n) := by
  refine isCompact_iff_compactSpace.1 (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have h₁ : Continuous fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => q.1 ⬝ᵥ q.1 := by fun_prop
    have h₂ : Continuous fun q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => q.1 ⬝ᵥ q.2 := by fun_prop
    have h₃ : IsClosed {q : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) | ∀ i, |q.2 i| ≤ 1} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    exact (isClosed_eq h₁ continuous_const).inter ((isClosed_eq h₂ continuous_const).inter h₃)
  · refine isBounded_iff_forall_norm_le.2 ⟨1, fun q hq => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => abs_le_one_iff_mul_self_le_one.2
        ((Finset.single_le_sum (f := fun j => q.1 j * q.1 j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)).trans_eq hq.1)
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hq.2.2

instance : CompactSpace (Space n) := Quot.compactSpace

/-- The coordinates of the point and of the vector, multiplied by a function that vanishes at
infinity. -/
def coordinates (n : ℕ) :
    C(ThomSpaceAt lineComplement BO.unitVectors n, ℝ × (ℕ → ℝ) × (ℕ → ℝ)) where
  toFun := Quot.lift (Sum.elim (fun d => (1 - supNorm d.1.2) •
    ((1 : ℝ), (fun i => d.1.1.point.1 i), fun i => d.1.2 i)) fun _ => 0) (by
      rintro _ _ ⟨d, rfl, rfl, hd⟩
      change (1 - supNorm d.1.2) • _ = (0 : ℝ × (ℕ → ℝ) × (ℕ → ℝ))
      rw [(supNorm_eq_one_iff d).2 hd, sub_self, zero_smul])
  continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2 ⟨by
    have h : Continuous fun d : disc lineComplement BO.unitVectors n => d.1 :=
      continuous_subtype_val
    have hp : Continuous fun d : disc lineComplement BO.unitVectors n => d.1.1.point :=
      continuous_snd.comp (continuous_subtype_val.comp h.fst)
    exact (continuous_const.sub (continuous_supNorm.comp h.snd)).smul (continuous_const.prodMk
      ((continuous_pi fun i => (BO.UnitVector.continuous_apply i).comp hp).prodMk
        (continuous_pi fun i => (RealInfinity.continuous_coord i).comp h.snd))), continuous_const⟩)

theorem eq_base_or_exists (x : Space n) :
    x = base ∨ ∃ q, x = mk q ∧ supNorm (toDisc q).1.2 < 1 := by
  induction x using SignThom.induction with
  | hq q =>
    rcases (supNorm_le_one (toDisc q)).lt_or_eq with h | h
    · exact Or.inr ⟨q, rfl, h⟩
    · obtain ⟨i, hi⟩ := (supNorm_eq_one_iff _).1 h
      refine Or.inl (mk_eq_base ?_)
      have hi' : i < n + 1 := lt_of_not_ge fun h' => by
        rw [show (toDisc q).1.2 i = 0 from RealInfty.incl_apply_eq_zero _ h'] at hi
        simp at hi
      exact ⟨⟨i, hi'⟩, (congrArg abs (RealInfty.incl_apply_val q.1.2 ⟨i, hi'⟩)).symm.trans hi⟩
  | hb => exact Or.inl rfl

theorem coordinates_toThom_mk (q : Disc n) : coordinates n (toThom n (mk q)) =
    (1 - supNorm (toDisc q).1.2) • ((1 : ℝ), (fun i => (toDisc q).1.1.point.1 i),
      fun i => (toDisc q).1.2 i) := rfl

theorem injective_coordinates_toThom (n : ℕ) :
    Function.Injective (coordinates n ∘ toThom n) := by
  have key (q : Disc n) (h : supNorm (toDisc q).1.2 < 1) : coordinates n (toThom n (mk q)) ≠ 0 :=
    fun h' => by
      have h₁ : (1 - supNorm (toDisc q).1.2) * 1 = 0 := congrArg Prod.fst h'
      linarith
  intro x x' e
  change coordinates n (toThom n x) = coordinates n (toThom n x') at e
  rcases eq_base_or_exists x with rfl | ⟨q, rfl, h⟩ <;>
    rcases eq_base_or_exists x' with rfl | ⟨q', rfl, h'⟩
  · rfl
  · exact (key q' h' e.symm).elim
  · exact (key q h e).elim
  · rw [coordinates_toThom_mk, coordinates_toThom_mk] at e
    have h₁ : (1 - supNorm (toDisc q).1.2) * 1 = (1 - supNorm (toDisc q').1.2) * 1 :=
      congrArg Prod.fst e
    have h₂ : supNorm (toDisc q).1.2 = supNorm (toDisc q').1.2 := by linarith
    rw [h₂] at e
    have h₃ := smul_right_injective _ (sub_ne_zero.2 h'.ne') e
    refine congrArg mk (Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
    · have h₄ := congrFun (congrArg (fun z => z.2.1) h₃) (Fin.rev i).1
      have h₅ (q : Disc n) : (toDisc q).1.1.point.1 (Fin.rev i) = q.1.1 i :=
        (RealInfty.incl_apply_val (q.1.1 ∘ Fin.rev) (Fin.rev i)).trans
          (congrArg q.1.1 (Fin.rev_rev i))
      exact (h₅ q).symm.trans (h₄.trans (h₅ q'))
    · have h₄ := congrFun (congrArg (fun z => z.2.2) h₃) i.1
      exact (RealInfty.incl_apply_val q.1.2 i).symm.trans
        (h₄.trans (RealInfty.incl_apply_val q'.1.2 i))

theorem isEmbedding_toThom (n : ℕ) : IsEmbedding (toThom n) :=
  .of_comp (toThom n).continuous (coordinates n).continuous
    (((coordinates n).comp (toThom n)).continuous.isClosedEmbedding
      (injective_coordinates_toThom n)).isEmbedding

/-- The unit vectors with at most `n + 1` coordinates. -/
def stageVectors (n : ℕ) : Set BO.unitVectors.E := {x : BO.UnitVector | x.1 ∈ stage (n + 1)}

theorem exists_unitVector_eq {x : BO.UnitVector} (hx : x ∈ stageVectors n) :
    ∃ y : {y : Fin (n + 1) → ℝ // y ⬝ᵥ y = 1}, unitVector y = x := by
  let y (i : Fin (n + 1)) : ℝ := x.1 (Fin.rev i)
  have hy : RealInfty.incl (n + 1) (y ∘ Fin.rev) = x.1 :=
    (congrArg _ (funext fun i => congrArg (fun j : Fin (n + 1) => x.1 j) (Fin.rev_rev i))).trans
      (RealInfty.incl_eq_of_mem_stage hx)
  refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
  rw [← x.2, ← hy, RealInfty.form_incl_incl]
  exact (Equiv.sum_comp Fin.revPerm fun i => y i * y i).symm

/-- The Thom space over the sphere `S^n` is the part of the Thom space over the homotopy pullback
where the path is constant and the unit vector has at most `n + 1` coordinates. -/
theorem range_toThom (n : ℕ) : range (toThom n) = flat (stageVectors n) n := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    induction x using SignThom.induction with
    | hq q =>
      intro d hd h
      obtain rfl := (thomMk_eq_thomMk_iff h).1 hd
      exact ⟨RealInfty.incl_mem_stage _, fun s => rfl⟩
    | hb => exact thomBase_mem_flat _
  · intro hz
    induction z using thomInduction with
    | hd d =>
      rcases (supNorm_le_one d).lt_or_eq with h | h
      · obtain ⟨hp, hs⟩ := hz d rfl h
        obtain ⟨y, hy⟩ := exists_unitVector_eq hp
        have hpath (s : I) : d.1.1.path s = lineComplement (unitVector y).line :=
          (hs s).trans (d.1.1.path_zero.trans (by rw [hy]; rfl))
        have hplane : d.1.1.plane = hyperplane ⟨y.1, ne_zero_of_dotProduct_eq_one y.2⟩ :=
          (StableGrassmannian.isClosedEmbedding_ofBO n).injective
            (d.1.1.path_one.symm.trans ((hpath 1).trans (lineComplement_eq _ rfl)))
        have hξ : pullbackPoint y = d.1.1 :=
          PrincipalPullback.ext hy (ContinuousMap.ext fun s => (hpath s).symm) hplane.symm
        obtain ⟨v, hv, hv'⟩ : d.1.2 ∈ (hyperplane ⟨y.1, ne_zero_of_dotProduct_eq_one y.2⟩).1 :=
          hplane ▸ d.2.1
        have hn : ∀ i, |v i| ≤ 1 := (incl_norm_le_iff zero_le_one).1 (hv' ▸ supNorm_le_one d)
        exact ⟨mk ⟨(y.1, v), y.2, hv, hn⟩, congrArg thomMk (Subtype.ext (Prod.ext hξ hv'))⟩
      · exact ⟨base, (thomMk_eq_thomBase_iff.2 h).symm⟩
    | hb => exact ⟨base, rfl⟩

end SignThom

open SignThom

/-- The map from the spectrum of the Thom spaces over the spheres to the equivariant Thom
spectrum. -/
def signThomMap : signThom ⟶ thomGSpectrum lineComplement BO.unitVectors where
  hom :=
    { app := toThom
      app_base := fun _ => rfl
      app_structMap := toThom_structMap }
  hom_act := toThom_act

/-- The map is a Borel weak equivalence. -/
theorem borelWeakEquivalences_signThomMap : borelWeakEquivalences ℤˣ signThomMap :=
  weakEquivalences_of_range_eq_flat signThomMap.hom (A := stageVectors)
    (fun _ _ h _ hx => stage_mono (Nat.succ_le_succ h) hx)
    (fun K hK => by
      obtain ⟨k, hk⟩ := exists_subset_stage_of_isCompact
        (hK.image (continuous_subtype_val (p := fun x => RealInfinity.form x x = 1)))
      exact ⟨k, fun x hx => stage_mono k.le_succ (hk ⟨x, hx, rfl⟩)⟩)
    isEmbedding_toThom range_toThom

/-- **The equivariant Thom spectrum of `1 - σ`.** The Thom spaces of the tangent bundles of the
spheres form, up to isomorphism in the homotopy category, the equivariant Thom spectrum of the map
`BO(1) → BO` that takes a line to its complement and of the double cover of `BO(1)` by the unit
vectors. -/
theorem nonempty_iso_signThom_equivariantThomSpectrum :
    Nonempty ((toBorelHomotopyCategory ℤˣ).obj signThom ≅ (toBorelHomotopyCategory ℤˣ).obj
      (equivariantThomSpectrum lineComplement BO.unitVectors 0)) :=
  ⟨Localization.isoOfHom (toBorelHomotopyCategory ℤˣ) (borelWeakEquivalences ℤˣ) signThomMap
    borelWeakEquivalences_signThomMap⟩

end GSpectrum
