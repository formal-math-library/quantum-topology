import Canon.Lemmas.MainEquivalence.InducedRoots.VacuumExchange
import Canon.Lemmas.SatakeTheory.Existence.Spinor.LagrangianMoves

/-!
# Vacuum lines in the sum of a quadratic module and a hyperbolic one

A quadratic module is the orthogonal sum of a module `V₁` and of two isotropic submodules `N`, `N'`.
Lagrangian submodules of `V₁` and submodules `E` of `N` give Lagrangian submodules of the sum.
Bases of two submodules of `N` modulo a third one identify the vacuum lines of `V₁` with those of
the sum.

## Main definitions

* `SatakeTheory.IsBasisModulo`: vectors whose classes are a basis of a quotient.
* `SatakeTheory.IsHyperbolicSum`: the sums.
* `SatakeTheory.IsFrameModulo`: generators of a quotient, with functionals that give the coefficients.
* `SatakeTheory.AreCreated`: elements of a Fock module that correspond to each other by two bases.

## Main results

* `SatakeTheory.IsHyperbolicSum.exists_isFrameModulo`: they exist for finite projective quotients.
* `SatakeTheory.IsHyperbolicSum.exists_inducedVacuum`: the isomorphism of vacuum lines.
* `SatakeTheory.AreCreated.det_smul`: other bases multiply it by determinants.
* `SatakeTheory.IsHyperbolicSum.areCreated_append_iff`: smaller submodules give the same.
* `SatakeTheory.AreCreated.map`: isometries take it to each other.
-/

open CliffordAlgebra QuadraticMap

namespace SatakeTheory

variable {R V V₁ : Type*} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup V₁] [Module R V₁]

/-- Vectors of `E` whose classes are a basis of the quotient by `K`. -/
structure IsBasisModulo (K E : Submodule R V) {p : ℕ} (v : Fin p → V) : Prop where
  le : K ≤ E
  mem (i : Fin p) : v i ∈ E
  existsUnique : ∀ x ∈ E, ∃! a : Fin p → R, x - ∑ i, a i • v i ∈ K

/-- Bases modulo submodules along injective maps. -/
theorem isBasisModulo_map_iff {K E : Submodule R V₁} {p : ℕ} {v : Fin p → V₁} {f : V₁ →ₗ[R] V}
    (hf : Function.Injective f) :
    IsBasisModulo (K.map f) (E.map f) (f ∘ v) ↔ IsBasisModulo K E v := by
  have hmem (M : Submodule R V₁) (x : V₁) : f x ∈ M.map f ↔ x ∈ M :=
    ⟨fun ⟨y, hy, h⟩ => hf h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  have e (x : V₁) (a : Fin p → R) : f x - ∑ i, a i • (f ∘ v) i = f (x - ∑ i, a i • v i) := by simp
  constructor
  · intro h
    refine ⟨fun x hx => (hmem E x).1 (h.le ⟨x, hx, rfl⟩), fun i => (hmem E _).1 (h.mem i),
      fun x hx => ?_⟩
    simpa only [e, hmem] using h.existsUnique (f x) ⟨x, hx, rfl⟩
  · intro h
    refine ⟨Submodule.map_mono h.le, fun i => ⟨v i, h.mem i, rfl⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa only [e, hmem] using h.existsUnique x hx

variable (Q : QuadraticForm R V) (Q₁ : QuadraticForm R V₁) (g : V₁ →ₗ[R] V) (N N' : Submodule R V)

/-- A quadratic module is the sum of the image of an isometry and of two isotropic submodules
orthogonal to it. -/
structure IsHyperbolicSum : Prop where
  form_map (x : V₁) : Q (g x) = Q₁ x
  isotropic : ∀ x ∈ N, Q x = 0
  isotropic' : ∀ x ∈ N', Q x = 0
  polar_eq_zero (x : V₁) : ∀ y ∈ N ⊔ N', polar Q (g x) y = 0
  exists_eq (x : V) : ∃ z, ∃ n ∈ N, ∃ n' ∈ N', g z + (n + n') = x

/-- A submodule of the first isotropic submodule with the vectors of the second orthogonal to it. -/
def polarSum (K : Submodule R V) : Submodule R V :=
  K ⊔ N' ⊓ K.orthogonalBilin (polarBilin Q)

/-- Vectors of `N'` orthogonal to `K` that give the coordinates for a basis modulo `K`. -/
structure IsDualModulo (K E : Submodule R V) {p : ℕ} (v w : Fin p → V) : Prop where
  isBasis : IsBasisModulo K E v
  mem (i : Fin p) : w i ∈ N'
  polar_eq_zero : ∀ x ∈ K, ∀ i, polar Q x (w i) = 0
  polar_eq (i j : Fin p) : polar Q (v i) (w j) = if i = j then 1 else 0

/-- Vectors of `E`, and vectors of `N'` orthogonal to `K`, such that every vector of `E` is the
combination of the first with its products with the second as coefficients, modulo `K`. -/
structure IsFrameModulo (K E : Submodule R V) {p : ℕ} (v w : Fin p → V) : Prop where
  le : K ≤ E
  mem (i : Fin p) : v i ∈ E
  mem' (i : Fin p) : w i ∈ N'
  polar_eq_zero : ∀ x ∈ K, ∀ i, polar Q x (w i) = 0
  sub_sum_mem : ∀ x ∈ E, x - ∑ i, polar Q x (w i) • v i ∈ K

variable {Q Q₁ g N N'}

theorem isDualModulo_iff {K E : Submodule R V} {p : ℕ} {v w : Fin p → V} :
    IsDualModulo Q N' K E v w ↔ IsFrameModulo Q N' K E v w ∧
      ∀ i j, polar Q (v i) (w j) = if i = j then 1 else 0 := by
  have key (h : ∀ i j, polar Q (v i) (w j) = if i = j then 1 else 0) (a : Fin p → R) (j) :
      polar Q (∑ i, a i • v i) (w j) = a j := by
    rw [polar_comm, polar_sum_smul_right]
    simp [polar_comm Q (w j), h]
  have key' (h : ∀ i j, polar Q (v i) (w j) = if i = j then 1 else 0)
      (hK : ∀ x ∈ K, ∀ i, polar Q x (w i) = 0) {x : V} {a : Fin p → R}
      (ha : x - ∑ i, a i • v i ∈ K) : a = fun i => polar Q x (w i) := funext fun j => by
    have := hK _ ha j
    rw [polar_sub_left, key h, sub_eq_zero] at this
    exact this.symm
  constructor
  · intro h
    refine ⟨⟨h.isBasis.le, h.isBasis.mem, h.mem, h.polar_eq_zero, fun x hx => ?_⟩, h.polar_eq⟩
    obtain ⟨a, ha⟩ := (h.isBasis.existsUnique x hx).exists
    obtain rfl := key' h.polar_eq h.polar_eq_zero ha
    exact ha
  · exact fun ⟨h, h'⟩ => ⟨⟨h.le, h.mem, fun x hx => ⟨_, h.sub_sum_mem x hx, fun a ha =>
      key' h' h.polar_eq_zero ha⟩⟩, h.mem', h.polar_eq_zero, h'⟩

/-- The coordinates for a basis modulo a submodule. -/
theorem IsBasisModulo.exists_coordinates {K E : Submodule R V} {p : ℕ} {v : Fin p → V}
    (h : IsBasisModulo K E v) :
    ∃ a : E →ₗ[R] (Fin p → R), ∀ (x : E) (b : Fin p → R), x - ∑ i, b i • v i ∈ K ↔ b = a x := by
  choose a ha ha' using fun x : E => h.existsUnique x.1 x.2
  refine ⟨{ toFun := a, map_add' := fun x y => ?_, map_smul' := fun r x => ?_ },
    fun x b => ⟨ha' x b, fun hb => hb ▸ ha x⟩⟩
  · refine (ha' _ _ ?_).symm
    have := add_mem (ha x) (ha y)
    simpa [add_smul, Finset.sum_add_distrib, add_sub_add_comm] using this
  · refine (ha' _ _ ?_).symm
    have := K.smul_mem r (ha x)
    simpa [smul_sub, Finset.smul_sum, smul_smul] using this

namespace IsHyperbolicSum

variable (h : IsHyperbolicSum Q Q₁ g N N') {M : Submodule R V₁} {K E : Submodule R V} {p : ℕ}
  {v w : Fin p → V}
include h

/-- **Functionals on `E` that vanish on `K`** are products with vectors of `N'`, if `K` contains the
vectors orthogonal to finitely many ones. -/
theorem exists_polar_eq (hL : IsLagrangian Q (M.map g ⊔ polarSum Q N' E)) (hE : E ≤ N)
    (hK : ∃ F : Finset V, ∀ x ∈ E, (∀ y ∈ F, polar Q x y = 0) → x ∈ K) {Y : Type*} [AddCommGroup Y]
    [Module R Y] {j : Y →ₗ[R] V} (hj : LinearMap.range j = E) (l : Y →ₗ[R] R)
    (hl : ∀ y, j y ∈ K → l y = 0) : ∃ w ∈ N', ∀ y, polar Q (j y) w = l y := by
  classical
  obtain ⟨F, hF⟩ := hK
  choose z n hn n' hn' he using h.exists_eq
  have hn₁ {x : V} (hx : x ∈ N) (y : V) : polar Q x (n' y) = polar Q x y := by
    conv_rhs => rw [← he y]
    rw [polar_add_right, polar_add_right, polar_comm _ x (g _),
      h.polar_eq_zero _ _ (Submodule.mem_sup_left hx),
      polar_eq_zero_of_isotropic h.isotropic hx (hn y), zero_add, zero_add]
  obtain ⟨m, e, f, hef, hf⟩ := hL.exists_isDualSystem (F.image n')
  have h₁ (i : Fin m) : ∃ x, ∀ y ∈ N', polar Q (e i) y = polar Q (j x) y := by
    obtain ⟨_, ⟨z, -, rfl⟩, y, hy, hi⟩ := Submodule.mem_sup.1 (hef.mem i)
    obtain ⟨x, hx, x', hx', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨x, rfl⟩ := hj.ge hx
    refine ⟨x, fun y hy => ?_⟩
    rw [← hi, polar_add_left, polar_add_left, h.polar_eq_zero _ _ (Submodule.mem_sup_right hy),
      polar_eq_zero_of_isotropic h.isotropic' hx'.1 hy, add_zero, zero_add]
  choose x hxe using h₁
  have hj' (y : Y) : j y ∈ E := hj.le ⟨y, rfl⟩
  refine ⟨n' (∑ i, l (x i) • f i), hn' _, fun y => ?_⟩
  have h₂ : j (y - ∑ i, polar Q (j y) (f i) • x i) ∈ K := by
    refine hF _ (hj' _) fun t ht => ?_
    have h₄ := polar_eq_zero_of_mem_deepPart hL.isotropic
      (hef.sub_sum_mem_deepPart (Submodule.mem_sup_right (Submodule.mem_sup_left (hj' y))))
      (hf _ (Finset.mem_image_of_mem n' ht))
    rw [← hn₁ (hE (hj' _)), ← h₄, map_sub, map_sum]
    simp only [map_smul]
    rw [polar_comm Q _ (n' t), polar_comm Q _ (n' t), polar_sub_right, polar_sub_right,
      polar_sum_smul_right, polar_sum_smul_right]
    simp only [polar_comm Q (n' t), hxe _ _ (hn' t)]
  have h₃ := hl _ h₂
  rw [map_sub, map_sum, sub_eq_zero] at h₃
  rw [hn₁ (hE (hj' _)), polar_sum_smul_right, h₃]
  simp [mul_comm]

/-- **Dual vectors exist** for a basis modulo a submodule that contains the vectors orthogonal to
finitely many ones. -/
theorem exists_isDualModulo (hL : IsLagrangian Q (M.map g ⊔ polarSum Q N' E)) (hE : E ≤ N)
    (hv : IsBasisModulo K E v)
    (hK : ∃ F : Finset V, ∀ x ∈ E, (∀ y ∈ F, polar Q x y = 0) → x ∈ K) :
    ∃ w, IsDualModulo Q N' K E v w := by
  obtain ⟨a, ha⟩ := hv.exists_coordinates
  have h₀ (x : E) (hx : x.1 ∈ K) : a x = 0 := ((ha x 0).1 (by simpa using hx)).symm
  choose w hw hw' using fun j => h.exists_polar_eq hL hE hK (Submodule.range_subtype E)
    (LinearMap.proj j ∘ₗ a) fun x hx => congrFun (h₀ x hx) j
  refine ⟨w, hv, hw, fun x hx j => (hw' j ⟨x, hv.le hx⟩).trans (congrFun (h₀ ⟨x, hv.le hx⟩ hx) j),
    fun i j => (hw' j ⟨v i, hv.mem i⟩).trans ?_⟩
  exact (congrFun ((ha ⟨v i, hv.mem i⟩ (Pi.single i 1)).1 (by simp [Pi.single_apply])) j).symm.trans
    (by simp [Pi.single_apply, eq_comm])

/-- **Frames exist** modulo such a submodule, if the quotient is finite and projective. -/
theorem exists_isFrameModulo (hL : IsLagrangian Q (M.map g ⊔ polarSum Q N' E)) (hE : E ≤ N)
    (hKE : K ≤ E) (hK : ∃ F : Finset V, ∀ x ∈ E, (∀ y ∈ F, polar Q x y = 0) → x ∈ K) {Y : Type*}
    [AddCommGroup Y] [Module R Y] {j : Y →ₗ[R] V} (hj : LinearMap.range j = E)
    [Module.Finite R (Y ⧸ K.comap j)] [Module.Projective R (Y ⧸ K.comap j)] :
    ∃ (p : ℕ) (v w : Fin p → V), IsFrameModulo Q N' K E v w := by
  obtain ⟨p, a, b, -, -, hab⟩ := Module.Finite.exists_comp_eq_id_of_projective R (Y ⧸ K.comap j)
  choose x hx using fun i => (K.comap j).mkQ_surjective (a (Pi.single i 1))
  choose w hw hw' using fun i => h.exists_polar_eq hL hE hK hj
    (LinearMap.proj i ∘ₗ b ∘ₗ (K.comap j).mkQ) fun y hy => congrFun ((congrArg b
      ((Submodule.Quotient.mk_eq_zero _).2 hy)).trans (map_zero b)) i
  refine ⟨p, j ∘ x, w, hKE, fun i => hj.le ⟨_, rfl⟩, hw, ?_, ?_⟩
  · intro y hy i
    obtain ⟨y, rfl⟩ := hj.ge (hKE hy)
    exact (hw' i y).trans (congrFun ((congrArg b ((Submodule.Quotient.mk_eq_zero _).2 hy)).trans
      (map_zero b)) i)
  · intro y hy
    obtain ⟨y, rfl⟩ := hj.ge hy
    have h₁ : y - ∑ i, b ((K.comap j).mkQ y) i • x i ∈ K.comap j := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      change (K.comap j).mkQ _ = 0
      rw [map_sub, map_sum, sub_eq_zero]
      refine (LinearMap.congr_fun hab _).symm.trans ?_
      rw [LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ a]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hx]
      congr! with l
      simp [Pi.single_apply, eq_comm]
    simpa [hw'] using h₁

/-- Sums of isotropic submodules are isotropic. -/
theorem isotropic_sum (hM : ∀ x ∈ M, Q₁ x = 0) (hE : E ≤ N) :
    ∀ x ∈ M.map g ⊔ polarSum Q N' E, Q x = 0 := by
  refine isotropic_map_sup g h.form_map hM (fun x hx => ?_) fun x y hy =>
    h.polar_eq_zero x y (sup_le_sup hE inf_le_left hy)
  obtain ⟨e, he, e', he', rfl⟩ := Submodule.mem_sup.1 hx
  rw [QuadraticMap.map_add Q, h.isotropic e (hE he), h.isotropic' e' he'.1, add_zero, zero_add]
  exact he'.2 e he

theorem isDualSystem (hd : IsDualModulo Q N' K E v w) :
    IsDualSystem Q (M.map g ⊔ polarSum Q N' E) v w :=
  ⟨fun i => Submodule.mem_sup_right (Submodule.mem_sup_left (hd.isBasis.mem i)),
    fun i => h.isotropic' _ (hd.mem i),
    fun i j => polar_eq_zero_of_isotropic h.isotropic' (hd.mem i) (hd.mem j), hd.polar_eq⟩

theorem deepPart_sup_span (hd : IsDualModulo Q N' K E v w) :
    deepPart Q (M.map g ⊔ polarSum Q N' E) w ⊔ Submodule.span R (Set.range w) =
      M.map g ⊔ polarSum Q N' K := by
  have h₁ {y : V} (hy : y ∈ N') (i : Fin p) : polar Q y (w i) = 0 :=
    polar_eq_zero_of_isotropic h.isotropic' hy (hd.mem i)
  have h₂ (i : Fin p) : w i ∈ N' ⊓ K.orthogonalBilin (polarBilin Q) :=
    ⟨hd.mem i, fun x hx => hd.polar_eq_zero x hx i⟩
  refine le_antisymm (sup_le ?_ (Submodule.span_le.2 ?_)) (sup_le ?_ (sup_le ?_ fun y hy => ?_))
  · rintro _ ⟨hx, hx'⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨e, he, e', he', rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨a, ha⟩ := (hd.isBasis.existsUnique e he).exists
    have h₃ (j : Fin p) : a j = 0 := by
      have h₃ := hx' j
      rw [polar_add_left, h.polar_eq_zero z _ (Submodule.mem_sup_right (hd.mem j)), zero_add,
        polar_add_left, h₁ he'.1, add_zero, ← sub_add_cancel e (∑ i, a i • v i), polar_add_left,
        hd.polar_eq_zero _ ha, zero_add, polar_comm, polar_sum_smul_right] at h₃
      simpa [polar_comm _ (w _), hd.polar_eq] using h₃
    refine add_mem (Submodule.mem_sup_left ⟨z, hz, rfl⟩) (Submodule.mem_sup_right
      (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right
        ⟨he'.1, fun x hx => he'.2 x (hd.isBasis.le hx)⟩)))
    simpa [h₃] using ha
  · rintro _ ⟨i, rfl⟩
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (h₂ i))
  · rintro _ ⟨z, hz, rfl⟩
    exact Submodule.mem_sup_left ⟨Submodule.mem_sup_left ⟨z, hz, rfl⟩, fun i =>
      h.polar_eq_zero z _ (Submodule.mem_sup_right (hd.mem i))⟩
  · exact fun x hx => Submodule.mem_sup_left ⟨Submodule.mem_sup_right (Submodule.mem_sup_left
      (hd.isBasis.le hx)), hd.polar_eq_zero x hx⟩
  · have h₄ := sub_mem hy (sum_mem (t := Finset.univ) fun i _ =>
      Submodule.smul_mem _ (polar Q (v i) y) (h₂ i))
    rw [← sub_add_cancel y (∑ i, polar Q (v i) y • w i)]
    refine add_mem (Submodule.mem_sup_left ⟨Submodule.mem_sup_right (Submodule.mem_sup_right
      ⟨h₄.1, fun x hx => ?_⟩), h₁ h₄.1⟩) (Submodule.mem_sup_right (sum_mem fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)))
    obtain ⟨a, ha⟩ := (hd.isBasis.existsUnique x hx).exists
    rw [← sub_add_cancel x (∑ i, a i • v i), map_add, LinearMap.add_apply, h₄.2 _ ha, zero_add,
      map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_sub, map_sum]
    simp [hd.polar_eq]

/-- Vacuum lines of sums are identified by the products of dual vectors. -/
theorem exists_vacuumEquiv (hd : IsDualModulo Q N' K E v w) (hM : ∀ x ∈ M, Q₁ x = 0) (hE : E ≤ N)
    {L : Submodule R V} : ∃ φ : vacuumLine Q L (M.map g ⊔ polarSum Q N' K) ≃ₗ[R]
      vacuumLine Q L (M.map g ⊔ polarSum Q N' E),
        (∀ y, (φ y).1 = vectorProd Q (v ∘ Fin.rev) • y.1) ∧
          ∀ t, (φ.symm t).1 = vectorProd Q w • t.1 :=
  (h.isDualSystem hd).exists_vacuumEquiv (h.isotropic_sum hM hE) (h.deepPart_sup_span hd)

end IsHyperbolicSum

/-- Two elements of a Fock module arise from one that a submodule kills, by the products of the
vectors `v` and of the vectors `u` in the reversed order. -/
def AreCreated {L : Submodule R V} (A : Submodule R V) {p q : ℕ} (v : Fin p → V) (u : Fin q → V)
    (s t : FockModule Q L) : Prop :=
  ∃ y ∈ vacuumLine Q L A, vectorProd Q (v ∘ Fin.rev) • y = s ∧ vectorProd Q (u ∘ Fin.rev) • y = t

theorem AreCreated.congr {L A : Submodule R V} {p q : ℕ} {v v' : Fin p → V} {u u' : Fin q → V}
    {s s' t t' : FockModule Q L} (h : AreCreated A v u s t) (hv : v = v') (hu : u = u')
    (hs : s = s') (ht : t = t') : AreCreated A v' u' s' t' := by
  subst hv hu hs ht
  exact h

namespace IsHyperbolicSum

variable (h : IsHyperbolicSum Q Q₁ g N N') {M₀ M₁ : Submodule R V₁}
  {K K' E₀ E₁ L L₀ L₁ : Submodule R V} {p q : ℕ} {v w : Fin p → V} {u x : Fin q → V}
include h

omit h in
theorem mem_polarSum (hv : IsDualModulo Q N' K E₀ v w) (i : Fin p) : w i ∈ polarSum Q N' K :=
  Submodule.mem_sup_right ⟨hv.mem i, fun x hx => hv.polar_eq_zero x hx i⟩

omit h in
/-- Products of dual vectors remove the vectors of a basis. -/
theorem _root_.SatakeTheory.IsDualModulo.vectorProd_smul_vectorProd_smul
    (hv : IsDualModulo Q N' K E₀ v w) {y : FockModule Q L}
    (hy : y ∈ vacuumLine Q L (M₁.map g ⊔ polarSum Q N' K)) :
    vectorProd Q w • vectorProd Q (v ∘ Fin.rev) • y = y := by
  have := SatakeTheory.vectorProd_smul_vectorProd_smul (e := w ∘ Fin.rev) (f := v ∘ Fin.rev) (t := y)
    (fun i j => by simp [polar_comm _ (w _), hv.polar_eq, Fin.rev_inj, eq_comm])
    fun i => hy _ (Submodule.mem_sup_right (mem_polarSum hv _))
  rwa [Function.comp_assoc, Fin.rev_involutive.comp_self, Function.comp_id] at this

omit h in
/-- Each of two such elements determines the other. -/
theorem _root_.SatakeTheory.AreCreated.right_unique (hv : IsDualModulo Q N' K E₀ v w)
    {s t t' : FockModule Q L} (ht : AreCreated (M₁.map g ⊔ polarSum Q N' K) v u s t)
    (ht' : AreCreated (M₁.map g ⊔ polarSum Q N' K) v u s t') : t = t' := by
  obtain ⟨y, hy, rfl, rfl⟩ := ht
  obtain ⟨y', hy', hs, rfl⟩ := ht'
  rw [← hv.vectorProd_smul_vectorProd_smul hy, ← hs, hv.vectorProd_smul_vectorProd_smul hy']

/-- **The isometry identifies vacuum lines.** -/
theorem exists_fockEquiv [Invertible (2 : R)] (hE₀ : E₀ ≤ N) (hM₀ : IsLagrangian Q₁ M₀)
    (hL₀ : IsLagrangian Q L₀) (e₀ : L₀ = M₀.map g ⊔ polarSum Q N' E₀)
    (hg : ∀ x ∈ M₀, g x ∈ L₀) {c : (CliffordAlgebra Q₁)ˣ} (hc : c ∈ vectorGroup Q₁)
    {ρ : V₁ ≃ₗ[R] V₁} {ν ε : Rˣ} (hs : IsSpinor Q₁ ρ ν ε c) (hρ : M₀.map (ρ : V₁ →ₗ[R] V₁) = M₁) :
    ∃ φ : vacuumLine Q₁ M₀ M₁ ≃ₗ[R] vacuumLine Q L₀ (M₁.map g ⊔ polarSum Q N' E₀),
      ∀ s, (φ s).1 = fockMap g h.form_map hg s.1 := by
  subst e₀
  obtain ⟨c', -, ρ', ν', ε', hs', hcc', hρ'⟩ := exists_isSpinor_map_sup g h.form_map
    (K := polarSum Q N' E₀) (fun z y hy => h.polar_eq_zero z y (sup_le_sup hE₀ inf_le_left hy))
    hc hs hρ
  obtain ⟨φ, hφ⟩ := hs.exists_vacuumEquiv hM₀ hρ
  obtain ⟨φ', hφ'⟩ := hs'.exists_vacuumEquiv hL₀ hρ'
  refine ⟨φ.symm ≪≫ₗ φ', fun s => ?_⟩
  obtain ⟨r, rfl⟩ := φ.surjective s
  rw [LinearEquiv.trans_apply, φ.symm_apply_apply, hφ, hφ', map_smulₛₗ, fockMap_smul_vacuum, hcc']
  rfl

/-- **Vacuum lines of sums.** -/
theorem exists_inducedVacuum [Invertible (2 : R)] (hE₀ : E₀ ≤ N) (hE₁ : E₁ ≤ N)
    (hM₀ : IsLagrangian Q₁ M₀)
    (hL₀ : IsLagrangian Q L₀) (e₀ : L₀ = M₀.map g ⊔ polarSum Q N' E₀)
    (e₁ : L₁ = M₁.map g ⊔ polarSum Q N' E₁)
    (hg : ∀ x ∈ M₀, g x ∈ L₀) {c : (CliffordAlgebra Q₁)ˣ} (hc : c ∈ vectorGroup Q₁)
    {ρ : V₁ ≃ₗ[R] V₁} {ν ε : Rˣ} (hs : IsSpinor Q₁ ρ ν ε c) (hρ : M₀.map (ρ : V₁ →ₗ[R] V₁) = M₁)
    (hv : IsDualModulo Q N' K E₀ v w) (hu : IsDualModulo Q N' K E₁ u x) :
    ∃ ψ : vacuumLine Q₁ M₀ M₁ ≃ₗ[R] vacuumLine Q L₀ L₁, ∀ s,
      AreCreated (M₁.map g ⊔ polarSum Q N' K) v u (fockMap g h.form_map hg s.1) (ψ s).1 := by
  have hM₁ : ∀ y ∈ M₁, Q₁ y = 0 := by
    rw [← hρ]
    rintro _ ⟨y, hy, rfl⟩
    exact (hs.map_form y).trans (hM₀.isotropic y hy)
  subst e₁
  obtain ⟨φ, hφ⟩ := h.exists_fockEquiv hE₀ hM₀ hL₀ e₀ hg hc hs hρ
  obtain ⟨α, hα, -⟩ := h.exists_vacuumEquiv hv hM₁ hE₀ (L := L₀)
  obtain ⟨β, hβ, -⟩ := h.exists_vacuumEquiv hu hM₁ hE₁ (L := L₀)
  exact ⟨φ ≪≫ₗ α.symm ≪≫ₗ β, fun s => ⟨(α.symm (φ s)).1, (α.symm (φ s)).2,
    by rw [← hα, α.apply_symm_apply, hφ], (hβ _).symm⟩⟩

end IsHyperbolicSum


/-- Products of vectors are reversed. -/
theorem reverse_vectorProd {n : ℕ} (v : Fin n → V) :
    reverse (vectorProd Q v) = vectorProd Q (v ∘ Fin.rev) := by
  have h : List.ofFn (fun i => ι Q ((v ∘ Fin.rev) i)) = (List.ofFn fun i => ι Q (v i)).reverse :=
    List.ext_getElem (by simp) fun i h h' => by
      simp only [List.getElem_ofFn, List.getElem_reverse, List.length_ofFn, Function.comp_apply]
      exact congrArg (fun j => ι Q (v j)) (Fin.ext (by simp [Fin.val_rev]; omega))
  have h' : (List.ofFn v).map (ι Q) = List.ofFn fun i => ι Q (v i) := List.map_ofFn
  rw [vectorProd, vectorProd, h, ← h', reverse_prod_map_ι]

theorem vectorProd_append_rev {p q : ℕ} (e : Fin p → V) (v : Fin q → V) :
    vectorProd Q (Fin.append e v ∘ Fin.rev) =
      vectorProd Q (v ∘ Fin.rev) * vectorProd Q (e ∘ Fin.rev) := by
  rw [← reverse_vectorProd, ← reverse_vectorProd, ← reverse_vectorProd, ← reverse.map_mul]
  congr 1
  have h : (fun i => ι Q (Fin.append e v i)) =
      Fin.append (fun i => ι Q (e i)) fun i => ι Q (v i) := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [vectorProd, h, List.ofFn_fin_append, List.prod_append]
  rfl

section Laws

variable {K E A L : Submodule R V} {p q r : ℕ} {v v' : Fin p → V} {u u' : Fin q → V} {e : Fin r → V}
  {s t : FockModule Q L}

/-- Products of vectors of an isotropic submodule act through its quotient by a submodule on what
the latter kills. -/
theorem vectorProd_smul_eq_of_sub_mem (hE : ∀ x ∈ E, Q x = 0) (hK : K ≤ E)
    (hv : ∀ i, v i ∈ E) (hvv' : ∀ i, v i - v' i ∈ K) (ht : t ∈ vacuumLine Q L K) :
    vectorProd Q v • t = vectorProd Q v' • t := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have hv' (i : Fin (p + 1)) : v' i ∈ E := by
      have := sub_mem (hv i) (hK (hvv' i))
      rwa [sub_sub_cancel] at this
    rw [vectorProd_succ, vectorProd_succ, mul_smul, mul_smul,
      ih (fun i => hv i.succ) fun i => hvv' i.succ, ← sub_eq_zero, ← sub_smul, ← map_sub]
    exact ι_smul_vectorProd_smul_eq_zero (fun i => polar_eq_zero_of_isotropic hE (hK (hvv' 0))
      (hv' i.succ)) (ht _ (hvv' 0))

/-- Other vectors multiply by the determinant. -/
theorem vectorProd_rev_smul_eq_det (hE : ∀ x ∈ E, Q x = 0) (hK : K ≤ E)
    (hv : ∀ i, v i ∈ E) (P : Matrix (Fin p) (Fin p) R) (hP : ∀ i, v' i - ∑ j, P i j • v j ∈ K)
    (ht : t ∈ vacuumLine Q L K) :
    vectorProd Q (v' ∘ Fin.rev) • t = P.det • vectorProd Q (v ∘ Fin.rev) • t := by
  have hv' (i : Fin p) : v' i ∈ E := by
    have := add_mem (hK (hP i)) (sum_mem (t := Finset.univ) fun j _ => E.smul_mem (P i j) (hv j))
    rwa [sub_add_cancel] at this
  rw [vectorProd_smul_eq_of_sub_mem (v := v' ∘ Fin.rev) hE hK (fun i => hv' _) (fun i => hP i.rev)
    ht, ← smul_assoc, ← Matrix.det_submatrix_equiv_self Fin.revPerm P,
    ← vectorProd_sum_smul (e := v ∘ Fin.rev) hE fun i => hv _]
  exact congrArg (fun w => vectorProd Q w • t) (funext fun i =>
    (Equiv.sum_comp Fin.revPerm fun j => P i.rev j • v j).symm)

/-- **Change of the vectors.** -/
theorem AreCreated.det_smul (h : AreCreated A v u s t) {E' : Submodule R V} (hE : ∀ x ∈ E, Q x = 0)
    (hE' : ∀ x ∈ E', Q x = 0) (hK : K ≤ E) (hK' : K ≤ E') (hA : K ≤ A) (hv : ∀ i, v i ∈ E)
    (hu : ∀ i, u i ∈ E') (P : Matrix (Fin p) (Fin p) R) (hP : ∀ i, v' i - ∑ j, P i j • v j ∈ K)
    (P' : Matrix (Fin q) (Fin q) R) (hP' : ∀ i, u' i - ∑ j, P' i j • u j ∈ K) :
    AreCreated A v' u' (P.det • s) (P'.det • t) := by
  obtain ⟨y, hy, rfl, rfl⟩ := h
  have hy' : y ∈ vacuumLine Q L K := fun x hx => hy x (hA hx)
  exact ⟨y, hy, vectorProd_rev_smul_eq_det hE hK hv P hP hy',
    vectorProd_rev_smul_eq_det hE' hK' hu P' hP' hy'⟩

/-- **Smaller submodules.** -/
theorem IsHyperbolicSum.areCreated_append_iff (h : IsHyperbolicSum Q Q₁ g N N') {M : Submodule R V₁}
    (hM : ∀ x ∈ M, Q₁ x = 0) {K' : Submodule R V} (hK : K ≤ N) {e' : Fin r → V}
    (he : IsDualModulo Q N' K' K e e') :
    AreCreated (M.map g ⊔ polarSum Q N' K') (Fin.append e v) (Fin.append e u) s t ↔
      AreCreated (M.map g ⊔ polarSum Q N' K) v u s t := by
  obtain ⟨φ, hφ, -⟩ := h.exists_vacuumEquiv he hM hK (L := L)
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    refine ⟨_, (φ ⟨y, hy⟩).2, ?_, ?_⟩ <;> rw [hφ, vectorProd_append_rev, mul_smul]
  · rintro ⟨y, hy, rfl, rfl⟩
    obtain ⟨x, hx⟩ := φ.surjective ⟨y, hy⟩
    have hx' := (hφ x).symm.trans (congrArg Subtype.val hx)
    refine ⟨x.1, x.2, ?_, ?_⟩ <;> rw [vectorProd_append_rev, mul_smul, hx']

end Laws

section Map

variable {R' V' V₁' : Type*} [CommRing R'] [AddCommGroup V'] [Module R' V'] [AddCommGroup V₁']
  [Module R' V₁'] {σ : R →+* R'} {Q' : QuadraticForm R' V'} {Q₁' : QuadraticForm R' V₁'}
  (f : V →ₛₗ[σ] V') (hf : ∀ x, Q' (f x) = σ (Q x))

/-- Isometries take products of vectors to products of their images. -/
theorem cliffordMap_vectorProd {p : ℕ} (v : Fin p → V) :
    cliffordMap f hf (vectorProd Q v) = vectorProd Q' (f ∘ v) := by
  rw [vectorProd, vectorProd, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact cliffordMap_ι f hf (v i)

/-- Maps of Fock modules commute as the isometries do. -/
theorem fockMap_comm {g' : V₁' →ₗ[R'] V'} {f₁ : V₁ →ₛₗ[σ] V₁'} (h : ∀ x, f (g x) = g' (f₁ x))
    (hg : ∀ x, Q (g x) = Q₁ x) (hg' : ∀ x, Q' (g' x) = Q₁' x) (hf₁ : ∀ x, Q₁' (f₁ x) = σ (Q₁ x))
    {L₁ : Submodule R V₁} {L : Submodule R V} {L₁' : Submodule R' V₁'} {L' : Submodule R' V'}
    (hL₁ : ∀ x ∈ L₁, g x ∈ L) (hL : ∀ x ∈ L, f x ∈ L') (hL₁' : ∀ x ∈ L₁, f₁ x ∈ L₁')
    (hL' : ∀ x ∈ L₁', g' x ∈ L') (s : FockModule Q₁ L₁) :
    fockMap f hf hL (fockMap g hg hL₁ s) = fockMap g' hg' hL' (fockMap f₁ hf₁ hL₁' s) :=
  (fockMap_fockMap g hg hL₁ (hg' := hf) (g'' := f.comp g) (hg'' := fun x => by simp [hf, hg])
    (fun _ => rfl) (fun _ => rfl) hL (fun x hx => hL _ (hL₁ x hx)) s).trans
    (fockMap_fockMap f₁ hf₁ hL₁' (hg' := hg') (g'' := f.comp g) (fun _ => rfl)
      (fun x => (h x).symm) hL' (fun x hx => hL _ (hL₁ x hx)) s).symm

variable {g' : V₁' →ₗ[R'] V'} {N₂ N₂' : Submodule R' V'} (h : IsHyperbolicSum Q' Q₁' g' N₂ N₂')
  {M₁ : Submodule R V₁} {M₁' : Submodule R' V₁'} {K E L : Submodule R V}
  {K' E' L' : Submodule R' V'}
  {p q : ℕ} {v w : Fin p → V} {u : Fin q → V} {s t : FockModule Q L} (hL : ∀ x ∈ L, f x ∈ L')

include h in
/-- **Naturality.** -/
theorem AreCreated.map (ht : AreCreated (M₁.map g ⊔ polarSum Q N' K) v u s t)
    (hv : IsDualModulo Q N' K E v w) (hv' : IsDualModulo Q' N₂' K' E' (f ∘ v) (f ∘ w))
    (hM : ∀ x ∈ M₁', Q₁' x = 0) (hE' : E' ≤ N₂)
    (hs : fockMap f hf hL s ∈ vacuumLine Q' L' (M₁'.map g' ⊔ polarSum Q' N₂' E')) :
    AreCreated (M₁'.map g' ⊔ polarSum Q' N₂' K') (f ∘ v) (f ∘ u) (fockMap f hf hL s)
      (fockMap f hf hL t) := by
  obtain ⟨φ, hφ, hφ'⟩ := h.exists_vacuumEquiv hv' hM hE' (L := L')
  obtain ⟨y, hy, rfl, rfl⟩ := ht
  have key := hv.vectorProd_smul_vectorProd_smul hy
  refine ⟨fockMap f hf hL y, ?_, ?_, ?_⟩
  · rw [← key, fockMap_smul, cliffordMap_vectorProd, ← hφ' ⟨_, hs⟩]
    exact (φ.symm ⟨_, hs⟩).2
  · rw [fockMap_smul, cliffordMap_vectorProd]
    rfl
  · rw [fockMap_smul, cliffordMap_vectorProd]
    rfl

end Map

end SatakeTheory
