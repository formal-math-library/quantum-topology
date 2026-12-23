/-
The class of a regular fibre in the fundamental group of a Seifert fibred space.
-/
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.CircleProduct
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.TwistedAlexander.Circle
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Subpath

/-!
# The class of a regular fibre

In an open tube of type `(p, q)` the fundamental group is infinite cyclic, and the regular fibres
run `q` times round it. So the image of `q` turns is, up to sign, a class at every point of the
tube, and two tubes give the same classes. In a space without boundary these classes are carried
to one another by every path.

## Main definitions

* `NormalSurfaces.SeifertClass.IsFibreClass`: a class of a regular fibre at a point.

## Main results

* `NormalSurfaces.SeifertClass.IsFibreClass.eq_or_eq_inv`: it is unique up to sign.
* `NormalSurfaces.SeifertClass.IsFibreClass.mulEquivOfPath`: paths carry it to fibre classes.
-/

open Set Topology FundamentalGroup Manifold3

namespace NormalSurfaces.SeifertClass

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An induced map at its own base point is the induced map. -/
theorem mapOfEq_rfl (f : C(X, Y)) {x : X} (g : FundamentalGroup X x) :
    mapOfEq f (rfl : f x = f x) g = map f x g := by
  simp [mapOfEq]

/-- Induced maps between given base points commute with the change of base point. -/
theorem mulEquivOfPath_mapOfEq (f : C(X, Y)) {a b : X} {x y : Y} (ha : f a = x) (hb : f b = y)
    (c : Path a b) (Γ : Path x y) (hΓ : ∀ t, Γ t = f (c t)) (g : FundamentalGroup X a) :
    fundamentalGroupMulEquivOfPath Γ (mapOfEq f ha g) =
      mapOfEq f hb (fundamentalGroupMulEquivOfPath c g) := by
  subst ha hb
  obtain rfl : Γ = c.map f.continuous := Path.ext (funext hΓ)
  rw [mapOfEq_rfl, mapOfEq_rfl, map_fundamentalGroupMulEquivOfPath]

/-- Induced maps between given base points compose. -/
theorem mapOfEq_mapOfEq {Z : Type*} [TopologicalSpace Z] (f : C(Y, Z)) (g : C(X, Y)) {a : X}
    {b : Y} {c : Z} (hg : g a = b) (hf : f b = c) (u : FundamentalGroup X a) :
    mapOfEq f hf (mapOfEq g hg u) =
      mapOfEq (f.comp g) ((congrArg f hg).trans hf) u := by
  subst hg hf
  rw [mapOfEq_rfl, mapOfEq_rfl, mapOfEq_rfl (f.comp g), map_comp_apply]

/-- Equal maps induce equal homomorphisms. -/
theorem mapOfEq_congr {f g : C(X, Y)} (e : f = g) {a : X} {x : Y} (hf : f a = x) (hg : g a = x)
    (u : FundamentalGroup X a) : mapOfEq f hf u = mapOfEq g hg u := by
  subst e
  rfl

/-- The winding number of a class of the open solid torus. -/
noncomputable def tubeEquiv (a : ℂ × Circle) :
    FundamentalGroup (ℂ × Circle) a ≃* Multiplicative ℤ :=
  homeoCircleProdEquiv (Homeomorph.prodComm ℂ Circle) a

/-- One turn round the open solid torus. -/
noncomputable def turn (a : ℂ × Circle) : FundamentalGroup (ℂ × Circle) a :=
  (tubeEquiv a).symm (Multiplicative.ofAdd 1)

/-- A turn is carried to a turn. -/
theorem mulEquivOfPath_turn {a b : ℂ × Circle} (c : Path a b) :
    fundamentalGroupMulEquivOfPath c (turn a) = turn b := by
  refine (tubeEquiv b).injective ?_
  have h : ∀ g, tubeEquiv b (fundamentalGroupMulEquivOfPath c g) = tubeEquiv a g := fun g => by
    simp only [tubeEquiv, homeoCircleProdEquiv_apply]
    rw [map_fundamentalGroupMulEquivOfPath, map_fundamentalGroupMulEquivOfPath]
    exact Circle.fundamentalGroupEquiv_mulEquivOfPath _ _
  rw [h]
  simp [turn]

/-- The positive class of the circle goes to the degree of the circle coordinate. -/
theorem mapOfEq_positiveGenerator (f : C(Circle, ℂ × Circle)) {z : Circle} {a : ℂ × Circle}
    (h : f z = a) :
    mapOfEq f h (Circle.positiveGenerator z) = turn a ^ Circle.degree (ContinuousMap.snd.comp f)
    := by
  subst h
  refine (tubeEquiv (f z)).injective ?_
  rw [mapOfEq_rfl, map_zpow, turn, MulEquiv.apply_symm_apply, tubeEquiv,
    homeoCircleProdEquiv_apply, ← map_comp_apply]
  refine (congrArg (Circle.fundamentalGroupEquiv _) (map_comp_apply _ _ z _).symm).trans ?_
  refine (Circle.fundamentalGroupEquiv_map _ z _).trans ?_
  rw [Circle.fundamentalGroupEquiv_positiveGenerator]
  rfl

/-- An injective map of the circle carries the positive class to itself or to its inverse. -/
theorem mapOfEq_positiveGenerator_of_injective (f : C(Circle, Circle)) (hf : Function.Injective f)
    {z w : Circle} (h : f z = w) :
    mapOfEq f h (Circle.positiveGenerator z) = Circle.positiveGenerator w ∨
      mapOfEq f h (Circle.positiveGenerator z) = (Circle.positiveGenerator w)⁻¹ := by
  subst h
  rw [mapOfEq_rfl]
  have e := Circle.fundamentalGroupEquiv_map f z (Circle.positiveGenerator z)
  rw [Circle.fundamentalGroupEquiv_positiveGenerator] at e
  rcases Circle.degree_eq_one_or_neg_one_of_injective f hf with hd | hd
  · refine Or.inl ((Circle.fundamentalGroupEquiv (f z)).injective ?_)
    rw [e, hd, zpow_one, Circle.fundamentalGroupEquiv_positiveGenerator]
  · refine Or.inr ((Circle.fundamentalGroupEquiv (f z)).injective ?_)
    rw [e, hd, zpow_neg_one, map_inv, Circle.fundamentalGroupEquiv_positiveGenerator]

/-- Inverting the circle reverses the class of a loop. -/
theorem mapOfEq_inv_positiveGenerator :
    mapOfEq (⟨fun θ : Circle => θ⁻¹, continuous_inv⟩ : C(Circle, Circle)) inv_one
      (Circle.positiveGenerator 1) = (Circle.positiveGenerator 1)⁻¹ := by
  have key : ∀ (f : C(Circle, Circle)) {z w : Circle} (h : f z = w),
      Circle.fundamentalGroupEquiv w (mapOfEq f h (Circle.positiveGenerator z)) =
        Multiplicative.ofAdd 1 ^ Circle.degree f := by
    intro f z w h
    subst h
    rw [mapOfEq_rfl, Circle.fundamentalGroupEquiv_map,
      Circle.fundamentalGroupEquiv_positiveGenerator]
  refine (Circle.fundamentalGroupEquiv 1).injective ?_
  rw [map_inv, Circle.fundamentalGroupEquiv_positiveGenerator, key,
    show (⟨fun θ : Circle => θ⁻¹, continuous_inv⟩ : C(Circle, Circle)) =
      ⟨fun θ : Circle => θ ^ (-1 : ℤ), continuous_zpow _⟩ from
      ContinuousMap.ext fun θ => (zpow_neg_one θ).symm, Circle.degree_zpow, zpow_neg_one]

/-- The orbit through a point of the open solid torus. -/
noncomputable def orbit (p : ℤ) (q : ℕ) (a : ℂ × Circle) : C(Circle, ℂ × Circle) :=
  ⟨fun θ => tubeAct p q θ a, continuous_tubeAct.comp (continuous_id.prodMk continuous_const)⟩

variable {p : ℤ} {q : ℕ} {a : ℂ × Circle}

/-- The orbit starts at its point. -/
theorem orbit_one : orbit p q a 1 = a :=
  tubeAct_one a

/-- The orbit runs `q` times round the torus. -/
theorem mapOfEq_orbit :
    mapOfEq (orbit p q a) orbit_one (Circle.positiveGenerator 1) = turn a ^ q := by
  rw [mapOfEq_positiveGenerator, ← zpow_natCast]
  congr 1
  have h := Circle.degree_zpow_mul_zpow ⟨fun z : Circle => z ^ (q : ℤ), continuous_zpow _⟩
    (ContinuousMap.const Circle a.2) 1 1
  rw [Circle.degree_zpow, Circle.degree_const, one_mul, mul_zero, add_zero] at h
  exact .trans (congrArg Circle.degree
    (ContinuousMap.ext fun θ => by simp [orbit, tubeAct])) h

/-- Off the core an orbit is embedded. -/
theorem injective_orbit (hpq : IsCoprime p q) (ha : a.1 ≠ 0) :
    Function.Injective (orbit p q a) := by
  intro θ η h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  have e₁ : θ ^ p = η ^ p := Subtype.ext (mul_right_cancel₀ ha h₁)
  have e₂ : θ ^ (q : ℤ) = η ^ (q : ℤ) := by simpa using mul_right_cancel h₂
  obtain ⟨u, v, huv⟩ := hpq
  rw [← zpow_one θ, ← zpow_one η, ← huv, zpow_add, zpow_add, mul_comm u, mul_comm v, zpow_mul,
    zpow_mul, zpow_mul, zpow_mul, e₁, e₂]

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The map of an open tube. -/
def tubeMap {φ : ℂ × Circle → M} (h : S.IsTube p q φ) : C(ℂ × Circle, M) :=
  ⟨φ, h.isOpenEmbedding.continuous⟩

/-- `d` is the class at `x` of a regular fibre, with either direction: the image of `q` turns of
a tube of type `(p, q)` through `x`. -/
def IsFibreClass (S : SeifertFibration M) {x : M} (d : FundamentalGroup M x) : Prop :=
  ∃ (p : ℤ) (q : ℕ) (φ : ℂ × Circle → M) (h : S.IsTube p q φ) (a : ℂ × Circle) (ha : φ a = x),
    d = mapOfEq (tubeMap h) ha (turn a ^ q) ∨ d⁻¹ = mapOfEq (tubeMap h) ha (turn a ^ q)

variable {φ ψ : ℂ × Circle → M} {p' : ℤ} {q' : ℕ} {b : ℂ × Circle} {x : M}

/-- Two tubes agree off their cores. -/
theorem fibreClass_eq_or_inv_of_ne_zero (h : S.IsTube p q φ) (h' : S.IsTube p' q' ψ)
    (ha : φ a = x) (hb : ψ b = x) (ha0 : a.1 ≠ 0) (hb0 : b.1 ≠ 0) :
    mapOfEq (tubeMap h) ha (turn a ^ q) = mapOfEq (tubeMap h') hb (turn b ^ q') ∨
      mapOfEq (tubeMap h) ha (turn a ^ q) = (mapOfEq (tubeMap h') hb (turn b ^ q'))⁻¹ := by
  have hemb : IsEmbedding (orbit p' q' b) :=
    ((orbit p' q' b).continuous.isClosedEmbedding (injective_orbit h'.isCoprime hb0)).isEmbedding
  have hmem : ∀ θ, φ (orbit p q a θ) ∈ range fun η => ψ (orbit p' q' b η) := fun θ => by
    have hr : S.fibres.r (φ a) (φ (orbit p q a θ)) := (h.rel_iff _ _).2 ⟨θ, rfl⟩
    rw [ha, ← hb] at hr
    obtain ⟨η, hη⟩ := (h'.rel_iff _ _).1 hr
    exact ⟨η, hη.symm⟩
  let e : Circle ≃ₜ range fun η => ψ (orbit p' q' b η) :=
    (h'.isOpenEmbedding.isEmbedding.comp hemb).toHomeomorph
  let s : C(Circle, Circle) :=
    ⟨fun θ => e.symm ⟨_, hmem θ⟩, e.symm.continuous.comp ((h.isOpenEmbedding.continuous.comp
      (orbit p q a).continuous).subtype_mk hmem)⟩
  have hs : ∀ θ, ψ (orbit p' q' b (s θ)) = φ (orbit p q a θ) := fun θ =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem θ⟩)
  have hsi : Function.Injective s := fun θ η hθ => injective_orbit h.isCoprime ha0
    (h.isOpenEmbedding.injective (by rw [← hs, ← hs, hθ]))
  have hs1 : s 1 = 1 := injective_orbit h'.isCoprime hb0 (h'.isOpenEmbedding.injective (by
    rw [hs, orbit_one, orbit_one, ha, hb]))
  have key : mapOfEq (tubeMap h) ha (turn a ^ q) = mapOfEq (tubeMap h') hb
      (mapOfEq (orbit p' q' b) orbit_one (mapOfEq s hs1 (Circle.positiveGenerator 1))) := by
    rw [← mapOfEq_orbit (p := p)]
    refine (mapOfEq_mapOfEq (tubeMap h) (orbit p q a) orbit_one ha _).trans ?_
    refine Eq.trans ?_ (mapOfEq_mapOfEq (tubeMap h') (orbit p' q' b) orbit_one hb _).symm
    refine Eq.trans ?_ (mapOfEq_mapOfEq _ s hs1 _ _).symm
    exact mapOfEq_congr (ContinuousMap.ext fun θ => (hs θ).symm) _ _ _
  rcases mapOfEq_positiveGenerator_of_injective s hsi hs1 with hg | hg
  · exact Or.inl (by rw [key, hg, mapOfEq_orbit])
  · exact Or.inr (by rw [key, hg, map_inv, mapOfEq_orbit, map_inv])

/-- A tube carries its fibre classes along its paths. -/
theorem mulEquivOfPath_tube (h : S.IsTube p q φ) {y : M} (ha : φ a = x) (hb : φ b = y)
    (c : Path a b) (Γ : Path x y) (hΓ : ∀ t, Γ t = φ (c t)) :
    fundamentalGroupMulEquivOfPath Γ (mapOfEq (tubeMap h) ha (turn a ^ q)) =
      mapOfEq (tubeMap h) hb (turn b ^ q) := by
  rw [mulEquivOfPath_mapOfEq (tubeMap h) ha hb c Γ hΓ, map_pow, mulEquivOfPath_turn]

/-- The core of a tube meets a slice of another one in finitely many points at most. -/
theorem finite_core_slice (h : S.IsTube p q φ) (h' : S.IsTube p' q' ψ) (w : Circle) :
    {z : ℂ | ∃ η, φ (z, w) = ψ (0, η)}.Finite := by
  rcases eq_empty_or_nonempty {z : ℂ | ∃ η, φ (z, w) = ψ (0, η)} with he | ⟨z₀, η₀, h₀⟩
  · rw [he]; exact finite_empty
  refine Set.Finite.subset (Polynomial.nthRoots q (z₀ ^ q)).toFinset.finite_toSet ?_
  rintro z ⟨η, hη⟩
  obtain ⟨θ, hθ⟩ := exists_zpow_eq (Int.natCast_ne_zero.2 h'.ne_zero) (η / η₀)
  have hr : S.fibres.r (φ (z₀, w)) (φ (z, w)) := by
    rw [h₀, hη]
    refine (h'.rel_iff _ _).2 ⟨θ, congrArg ψ (Prod.ext (by simp [tubeAct]) ?_)⟩
    rw [zpow_natCast] at hθ
    simp [tubeAct, hθ]
  obtain ⟨θ', hθ'⟩ := (h.rel_iff _ _).1 hr
  have hp := (tubeProj_eq_iff h.isCoprime h.ne_zero).2 ⟨θ', h.isOpenEmbedding.injective hθ'⟩
  have := mul_right_cancel₀ (Circle.coe_ne_zero _) hp
  simp [Polynomial.mem_nthRoots (Nat.pos_of_ne_zero h.ne_zero), this]

/-- Two tubes through a point give the same class up to sign. -/
theorem fibreClass_eq_or_inv (h : S.IsTube p q φ) (h' : S.IsTube p' q' ψ)
    (ha : φ a = x) (hb : ψ b = x) :
    mapOfEq (tubeMap h) ha (turn a ^ q) = mapOfEq (tubeMap h') hb (turn b ^ q') ∨
      mapOfEq (tubeMap h) ha (turn a ^ q) = (mapOfEq (tubeMap h') hb (turn b ^ q'))⁻¹ := by
  have hO : IsOpen {z : ℂ | φ (z, a.2) ∈ range ψ} :=
    h'.isOpenEmbedding.isOpen_range.preimage
      (h.isOpenEmbedding.continuous.comp (Continuous.prodMk_left a.2))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO a.1 ⟨b, hb.trans ha.symm⟩
  obtain ⟨z, hz, hzbad⟩ := ((infinite_of_mem_nhds a.1 (Metric.ball_mem_nhds _ hε)).sdiff
    ((finite_core_slice h h' a.2).insert 0)).nonempty
  let c : Path a (z, a.2) :=
    ((Path.segment a.1 z).prod (Path.refl a.2))
  have hc : ∀ t, φ (c t) ∈ range ψ := fun t => hball ((convex_ball a.1 ε).segment_subset
    (Metric.mem_ball_self hε) hz ((Path.range_segment a.1 z).subset (mem_range_self t)))
  let e : ℂ × Circle ≃ₜ range ψ := h'.isOpenEmbedding.isEmbedding.toHomeomorph
  let c' : Path b (e.symm ⟨φ (z, a.2), by simpa using hc 1⟩) :=
    { toFun := fun t => e.symm ⟨φ (c t), hc t⟩
      continuous_toFun := e.symm.continuous.comp
        ((h.isOpenEmbedding.continuous.comp c.continuous).subtype_mk hc)
      source' := e.symm_apply_eq.2 (Subtype.ext (by simp [e, ha, hb]))
      target' := by simp }
  have hc' : ∀ t, ψ (c' t) = φ (c t) := fun t =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hc t⟩)
  let Γ : Path x (φ (z, a.2)) := (c.map h.isOpenEmbedding.continuous).cast ha.symm rfl
  have hb' : ψ (c' 1) = φ (z, a.2) := by rw [hc', c.target]
  rw [c'.target] at hb'
  have h₁ := mulEquivOfPath_tube h ha rfl c Γ fun _ => rfl
  have h₂ := mulEquivOfPath_tube h' hb hb' c' Γ fun t => (hc' t).symm
  rcases fibreClass_eq_or_inv_of_ne_zero h h' rfl hb' (fun h0 => hzbad (Or.inl h0))
    (fun h0 => hzbad (Or.inr ⟨_, (hb'.symm.trans (congrArg ψ (Prod.ext h0 rfl)))⟩)) with e' | e'
  · exact Or.inl ((fundamentalGroupMulEquivOfPath Γ).injective (by rw [h₁, h₂, e']))
  · exact Or.inr ((fundamentalGroupMulEquivOfPath Γ).injective (by rw [h₁, map_inv, h₂, e']))

variable {d d' : FundamentalGroup M x}

/-- A fibre class is the class of every tube through its point, up to sign. -/
theorem IsFibreClass.eq_or_inv_tube (hd : IsFibreClass S d) (h : S.IsTube p q φ) (ha : φ a = x) :
    d = mapOfEq (tubeMap h) ha (turn a ^ q) ∨ d = (mapOfEq (tubeMap h) ha (turn a ^ q))⁻¹ := by
  obtain ⟨p', q', ψ, h', b, hb, e⟩ := hd
  rcases fibreClass_eq_or_inv h h' ha hb with e' | e' <;> rcases e with e | e
  all_goals rw [e', ← e]; simp

/-- The inverse of a fibre class is one. -/
theorem IsFibreClass.inv (hd : IsFibreClass S d) : IsFibreClass S d⁻¹ := by
  obtain ⟨p', q', ψ, h', b, hb, e⟩ := hd
  exact ⟨p', q', ψ, h', b, hb, e.symm.imp id fun e => (inv_inv d).trans e⟩

/-- The fibre class at a point is unique up to sign. -/
theorem IsFibreClass.eq_or_eq_inv (hd : IsFibreClass S d) (hd' : IsFibreClass S d') :
    d' = d ∨ d' = d⁻¹ := by
  obtain ⟨p', q', ψ, h', b, hb, e⟩ := hd'
  rcases hd.eq_or_inv_tube h' hb with e' | e' <;> rcases e with e | e
  all_goals rw [e', ← e]; simp

/-- A path with other names for its ends carries fibre classes when the path does. -/
theorem isFibreClass_of_cast {y x' y' : M} (hx : x' = x) (hy : y' = y) (Γ : Path x y)
    (H : ∀ e : FundamentalGroup M x', IsFibreClass S e →
      IsFibreClass S (fundamentalGroupMulEquivOfPath (Γ.cast hx hy) e))
    (hd : IsFibreClass S d) : IsFibreClass S (fundamentalGroupMulEquivOfPath Γ d) := by
  subst hx hy
  exact H d hd

/-- Inside one tube paths carry fibre classes to fibre classes. -/
theorem IsFibreClass.mulEquivOfPath_of_tube {y : M} (hd : IsFibreClass S d)
    (h : S.IsTube p q φ) (Γ : Path x y) (hΓ : range Γ ⊆ range φ) :
    IsFibreClass S (fundamentalGroupMulEquivOfPath Γ d) := by
  let e : ℂ × Circle ≃ₜ range φ := h.isOpenEmbedding.isEmbedding.toHomeomorph
  let c : Path (e.symm ⟨Γ 0, hΓ ⟨0, rfl⟩⟩) (e.symm ⟨Γ 1, hΓ ⟨1, rfl⟩⟩) :=
    { toFun := fun t => e.symm ⟨Γ t, hΓ ⟨t, rfl⟩⟩
      continuous_toFun := e.symm.continuous.comp (Γ.continuous.subtype_mk _)
      source' := rfl
      target' := rfl }
  have hc : ∀ t, φ (c t) = Γ t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
  have hx : φ (c 0) = x := by rw [hc, Γ.source]
  have hy : φ (c 1) = y := by rw [hc, Γ.target]
  rw [c.source] at hx
  rw [c.target] at hy
  have ht := mulEquivOfPath_tube h hx hy c Γ fun t => (hc t).symm
  rcases hd.eq_or_inv_tube h hx with e' | e'
  · exact ⟨p, q, φ, h, _, hy, Or.inl (by rw [e', ht])⟩
  · exact ⟨p, q, φ, h, _, hy, Or.inr (by rw [e', map_inv, ht, inv_inv])⟩

/-- Paths carry fibre classes to fibre classes. -/
theorem IsFibreClass.mulEquivOfPath {y : M} (hM : TopManifold.boundary 3 M = ∅)
    (hd : IsFibreClass S d) (Γ : Path x y) :
    IsFibreClass S (fundamentalGroupMulEquivOfPath Γ d) := by
  let c : {φ : ℂ × Circle → M // ∃ p q, S.IsTube p q φ} → Set unitInterval :=
    fun φ => Γ ⁻¹' range φ.1
  obtain ⟨t, ht0, htm, ⟨m, hm⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval (c := c)
    (fun ⟨φ, p, q, h⟩ => h.isOpenEmbedding.isOpen_range.preimage Γ.continuous)
    fun s _ => by
      obtain ⟨p, q, φ, h, -, hφ⟩ := S.exists_isTube hM (Γ s) (W := univ) Filter.univ_mem
      exact mem_iUnion.2 ⟨⟨φ, p, q, h⟩, (0, 1), hφ⟩
  have hn : ∀ n, ∀ e : FundamentalGroup M (Γ 0), IsFibreClass S e →
      IsFibreClass S (fundamentalGroupMulEquivOfPath (Γ.subpath 0 (t n)) e) := by
    intro n
    induction n with
    | zero =>
      intro e he
      rw [ht0, Path.subpath_self, fundamentalGroupMulEquivOfPath_refl]
      exact he
    | succ n ih =>
      intro e he
      obtain ⟨⟨φ, p, q, h⟩, hφ⟩ := ht n
      have hr : range (Γ.subpath (t n) (t (n + 1))) ⊆ range φ := by
        rw [Path.range_subpath_of_le _ _ _ (htm (Nat.le_succ n))]
        exact image_subset_iff.2 hφ
      have h' := (ih e he).mulEquivOfPath_of_tube h _ hr
      rw [← fundamentalGroupMulEquivOfPath_trans, fundamentalGroupMulEquivOfPath_congr
        ⟨Path.Homotopy.subpathTransSubpath Γ 0 (t n) (t (n + 1))⟩] at h'
      exact h'
  refine isFibreClass_of_cast Γ.source Γ.target Γ (fun e he => ?_) hd
  have h' := hn m e he
  rw [hm m le_rfl, Path.subpath_zero_one] at h'
  exact h'

/-- At a regular point the class of the fibre through it is a fibre class. -/
theorem isFibreClass_orbit (h : S.IsTube p q φ) (ha : φ a = x) :
    IsFibreClass S (mapOfEq ((tubeMap h).comp (orbit p q a)) ((congrArg φ orbit_one).trans ha)
      (Circle.positiveGenerator 1)) :=
  ⟨p, q, φ, h, a, ha, Or.inl ((mapOfEq_mapOfEq (tubeMap h) _ orbit_one ha _).symm.trans
      (congrArg _ mapOfEq_orbit))⟩

end NormalSurfaces.SeifertClass
