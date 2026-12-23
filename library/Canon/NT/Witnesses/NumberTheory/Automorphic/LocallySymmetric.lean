import Canon.NumberTheory.Automorphic.LocallySymmetric
import Mathlib.Topology.Instances.ZMod

open CategoryTheory

namespace NT.Witnesses.NumberTheory.Automorphic.LocallySymmetric

open scoped Pointwise in
/-- In an abelian group every subgroup `K` gives a Hecke pair: `KgK = gK` is a single coset. -/
instance isHeckeTriple_top {A : Type*} [CommGroup A] (K : Subgroup A) :
    IsHeckeTriple (⊤ : Submonoid A) K K := by
  have hr : K.relIndex K ≠ 0 := by simp
  have hc (g : A) : ConjAct.toConjAct g • K = K := by
    first
      | exact Subgroup.Normal.conjAct inferInstance _
      | (ext x; simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def])
  have hg (g : A) : (ConjAct.toConjAct g • K).relIndex K ≠ 0 ∧
      K.relIndex (ConjAct.toConjAct g • K) ≠ 0 := by
    rw [hc]
    exact ⟨hr, hr⟩
  first
    | infer_instance
    | (constructor <;>
        (first
          | exact le_top
          | exact And.intro hr hr
          | (intro g _; exact hg g)
          | (intro g _; exact (hg g).symm)
          | (intros; simp [hc])))

/-- In an abelian group the double coset `KaK` is the coset `aK`. -/
theorem mem_doubleCoset_iff {A : Type*} [CommGroup A] (K : Subgroup A) (a x : A) :
    x ∈ DoubleCoset.doubleCoset a (K : Set A) K ↔ (x : A ⧸ K) = (a : A ⧸ K) := by
  constructor
  · intro hx
    obtain ⟨k, hk, l, hl, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    have e : (k * a * l)⁻¹ * a = (k * l)⁻¹ := by
      rw [mul_right_comm, mul_inv, inv_mul_cancel_right]
    refine QuotientGroup.eq.2 ?_
    rw [e]
    exact K.inv_mem (K.mul_mem hk hl)
  · intro hx
    exact DoubleCoset.mem_doubleCoset.2 ⟨1, K.one_mem, a⁻¹ * x, QuotientGroup.eq.1 hx.symm, by
      rw [one_mul, mul_inv_cancel_left]⟩

theorem mk_eq_mk_iff {A : Type*} [CommGroup A] (K : Subgroup A) (a b : A) :
    DoubleCoset.mk K K a = DoubleCoset.mk K K b ↔ (a : A ⧸ K) = (b : A ⧸ K) :=
  ⟨fun h => ((mem_doubleCoset_iff K a b).1
      (DoubleCoset.mem_doubleCoset.2 ((DoubleCoset.eq K K a b).1 h))).symm,
    fun h => (DoubleCoset.eq K K a b).2
      (DoubleCoset.mem_doubleCoset.1 ((mem_doubleCoset_iff K a b).2 h.symm))⟩

/-- In an abelian group the product of `KgK` and `KhK` in the Hecke algebra is `KghK`. -/
theorem heckeConv_indicator {A : Type*} [CommGroup A] (K : Subgroup A) (g h x : A) :
    K.heckeConv ℤ ((DoubleCoset.doubleCoset g (K : Set A) K).indicator 1)
      ((DoubleCoset.doubleCoset h (K : Set A) K).indicator 1) x =
      (DoubleCoset.doubleCoset (g * h) (K : Set A) K).indicator (1 : A → ℤ) x := by
  classical
  rw [Subgroup.heckeConv, finsum_eq_single _ (g : A ⧸ K)]
  · by_cases hx : (x : A ⧸ K) = (g : A ⧸ K) * (h : A ⧸ K)
    · simp [Set.indicator_apply, mem_doubleCoset_iff, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.out_eq', hx]
    · simp [Set.indicator_apply, mem_doubleCoset_iff, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_mul_eq_iff_eq_mul, hx]
  · intro y hy
    simp [Set.indicator_apply, mem_doubleCoset_iff, QuotientGroup.out_eq', hy]

/-- The Hecke action of an abelian group `A` at level `K` on `R`-valued functions on `A/K`:
`T_g f = f(· g)` (for `GL_1` the double coset `KgK = gK` acts by translation). -/
def translationHeckeAction {A : Type*} [CommGroup A] (K : Subgroup A) (R : Type*)
    [CommRing R] : HeckeAction K R (A ⧸ K → R) where
  op g := LinearMap.funLeft R R (· * (g : A ⧸ K))
  op_one := by ext f x; simp
  op_mul_mem g k hk k' hk' := by
    have h1 : ((k : A) : A ⧸ K) = 1 := (QuotientGroup.eq_one_iff k).2 hk
    have h2 : ((k' : A) : A ⧸ K) = 1 := (QuotientGroup.eq_one_iff k').2 hk'
    ext f x
    simp [QuotientGroup.mk_mul, h1, h2]
  op_mul g h := by
    have hout : (((DoubleCoset.mk K K (g * h)).out : A) : A ⧸ K) = ((g * h : A) : A ⧸ K) :=
      (mk_eq_mk_iff K _ _).1 (DoubleCoset.out_eq' K K (DoubleCoset.mk K K (g * h)))
    rw [finsum_eq_single _ (DoubleCoset.mk K K (g * h))]
    · rw [heckeConv_indicator K g h,
        Set.indicator_of_mem ((mem_doubleCoset_iff K _ _).2 hout), Pi.one_apply]
      refine Eq.trans ?_ (one_smul ℤ _).symm
      refine LinearMap.ext fun f => funext fun x => ?_
      change f (x * (g : A ⧸ K) * (h : A ⧸ K)) =
        f (x * (((DoubleCoset.mk K K (g * h)).out : A) : A ⧸ K))
      rw [hout, QuotientGroup.mk_mul, mul_assoc]
    · intro D hD
      have hn : D.out ∉ DoubleCoset.doubleCoset (g * h) (K : Set A) K := fun hm =>
        hD ((DoubleCoset.out_eq' K K D).symm.trans
          ((mk_eq_mk_iff K _ _).2 ((mem_doubleCoset_iff K _ _).1 hm)))
      rw [heckeConv_indicator K g h, Set.indicator_of_notMem hn]
      exact zero_smul ℤ _

/-- The Hecke operators of `GL_1/ℚ` at level `5` on `H^0(X_K; ℤ) = ℤ^{X_K}`,
`X_K = (ℤ/5)^× / {±1}`: the operator `T_g` translates by the class of `g ∈ (ℤ/5)^×`. -/
def heckeActionGL1Level5 :
    HeckeAction (Subgroup.zpowers (-1 : (ZMod 5)ˣ)) ℤ
      ((ZMod 5)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 5)ˣ) → ℤ) :=
  translationHeckeAction _ ℤ

/-- Reduction `(ℤ/p^m)^× → (ℤ/p^m')^×` for `m' ≤ m`. -/
def towerMap (p : ℕ) {m m' : ℕ} (h : m' ≤ m) : (ZMod (p ^ m))ˣ →* (ZMod (p ^ m'))ˣ :=
  Units.map (ZMod.castHom (pow_dvd_pow p h) _).toMonoidHom

theorem towerMap_id (p m : ℕ) (x : (ZMod (p ^ m))ˣ) : towerMap p le_rfl x = x :=
  Units.ext (ZMod.cast_id _ _)

theorem towerMap_comp (p : ℕ) {m m' m'' : ℕ} (h : m' ≤ m) (h' : m'' ≤ m')
    (x : (ZMod (p ^ m))ˣ) : towerMap p (h'.trans h) x = towerMap p h' (towerMap p h x) :=
  Units.ext (congrArg (fun φ : ZMod (p ^ m) →+* ZMod (p ^ m'') => φ (x : ZMod (p ^ m)))
    (ZMod.castHom_comp (pow_dvd_pow p h') (pow_dvd_pow p h)).symm)

/-- The `p`-adic tower of `GL_1/ℚ`: at level `K_p = 1 + p^m ℤ_p` (tame level `∏_{ℓ≠p} ℤ_ℓ^×`,
`K_∞ = ℝ^×_{>0}`) the space is `(ℤ/p^m)^×`, discrete; the level maps are reduction mod `p^m'`. -/
def unitsTower (p : ℕ) [NeZero p] : LevelTower ℕᵒᵈ where
  space :=
    { obj m := TopCat.of (ZMod (p ^ OrderDual.ofDual m))ˣ
      map h := TopCat.ofHom ⟨towerMap p (leOfHom h), continuous_of_discreteTopology⟩
      map_id m := by ext x; exact congrArg Units.val (towerMap_id p _ x)
      map_comp f g := by
        ext x; exact congrArg Units.val (towerMap_comp p (leOfHom f) (leOfHom g) x) }
  isProperMap_map h := Continuous.isProperMap (ContinuousMap.continuous _)

/-- The `3`-adic tower `m ↦ (ℤ/3^m)^×` of locally symmetric spaces of `GL_1/ℚ`. -/
def unitsTowerThree : LevelTower ℕᵒᵈ :=
  unitsTower 3

end NT.Witnesses.NumberTheory.Automorphic.LocallySymmetric
