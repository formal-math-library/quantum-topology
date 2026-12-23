import Canon.Lemmas.DerivedGeometry.Covectors.DualNumbers
import Canon.Lemmas.DerivedGeometry.Covectors.Vertical
import Canon.Lemmas.SatakeTheory.VacuumChart.Scaling

/-!
# The homogeneous parts of vertical fields

The vertical fields of a point of a prestack form a module that is stable under automorphisms of the
point. So if the multiplicative group acts on the maps out of the point, the parts of all degrees of
a vertical field are vertical.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.verticalDerivations`: the module of vertical fields.
* `DerivedGeometry.ClassicalPrestack.IsVertical.conj`: automorphisms.
* `DerivedGeometry.ClassicalPrestack.IsVertical.exists_homogeneous`: the homogeneous parts.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

section Sums

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {w : X.obj}

/-- Vertical derivations satisfy the product rule. -/
theorem IsVertical.leibniz {D : X.p.obj w →ₗ[k] X.p.obj w} (hD : IsVertical D) (x y : X.p.obj w) :
    D (x * y) = x * D y + y * D x := by
  obtain ⟨t, a, b, p, E, hE, -, hb, -, hEb⟩ := hD
  have h (r) : (X.p.map p).hom ((X.p.map b).hom r) = r := by
    have := congrArg X.p.map hb
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom this) r
  rw [← hEb, ← hEb, ← hEb, map_mul, hE, h, h]

variable {s : X.obj} {i : w ⟶ s} {q : s ⟶ w} {e : DualNumber (X.p.obj w) ≃ₐ[k] X.p.obj s}
  (hi : ∀ r, (X.p.map i).hom r = e (.inl r)) (hq : ∀ z, (X.p.map q).hom (e z) = z.fst)
  (hiq : i ≫ q = 𝟙 w)

include hi hq hiq

/-- A vertical derivation is the difference of two maps to the constant deformation. -/
theorem IsVertical.exists_hom {D : X.p.obj w →ₗ[k] X.p.obj w} (hD : IsVertical D) :
    ∃ b : w ⟶ s, b ≫ q = 𝟙 w ∧ ∀ r, (X.p.map b).hom r = e (.inl r + .inr (D r)) := by
  obtain ⟨t, a, b, p, E, hE, ha, hb, hEa, hEb⟩ := hD
  have h1 : E 1 = 0 := by simpa using hE 1 1
  have hp {c : w ⟶ t} (hc : c ≫ p = 𝟙 w) (r) : (X.p.map p).hom ((X.p.map c).hom r) = r := by
    have := congrArg X.p.map hc
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom this) r
  let α : X.p.obj t →ₐ[k] DualNumber (X.p.obj w) :=
    { toFun := fun x => .inl ((X.p.map p).hom x) + .inr (E x)
      map_one' := by ext <;> simp [h1]
      map_mul' := fun x y => by ext <;> simp [hE x y, mul_comm (E x)]
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp
      commutes' := fun x => by
        rw [Algebra.algebraMap_eq_smul_one, E.map_smul, h1]
        ext <;> simp [Algebra.algebraMap_eq_smul_one] }
  obtain ⟨χ, hχ, haχ⟩ := X.exists_factor a i (CommAlgCat.ofHom ((e : _ →ₐ[k] _).comp α)) (by
    ext r
    refine (hi r).trans (congrArg e ?_)
    change _ = TrivSqZeroExt.inl ((X.p.map p).hom ((X.p.map a).hom r)) +
      TrivSqZeroExt.inr (E ((X.p.map a).hom r))
    rw [hEa, hp ha, TrivSqZeroExt.inr_zero, add_zero])
  have hχq : χ ≫ q = p := X.hom_ext_of_factor a (by
    rw [Functor.map_comp, hχ]
    ext x
    exact (hq _).trans (by simp [α])) (by rw [← Category.assoc, haχ, hiq, ha])
  refine ⟨b ≫ χ, by rw [Category.assoc, hχq, hb], fun r => ?_⟩
  rw [Functor.map_comp, hχ]
  change e (TrivSqZeroExt.inl ((X.p.map p).hom ((X.p.map b).hom r)) +
    TrivSqZeroExt.inr (E ((X.p.map b).hom r))) = _
  rw [hp hb, hEb]

omit hi hq hiq in
/-- **Sums of vertical derivations are vertical.** -/
theorem IsVertical.add {D D' : X.p.obj w →ₗ[k] X.p.obj w} (hD : IsVertical D)
    (hD' : IsVertical D') : IsVertical (D + D') := by
  obtain ⟨s, i, q, e, hiq, hi, hq⟩ := exists_dualNumber w
  obtain ⟨b, hb, hbD⟩ := hD.exists_hom hi hq hiq
  obtain ⟨b', hb', hbD'⟩ := hD'.exists_hom hi hq hiq
  have h1 : D 1 = 0 := by simpa using hD.leibniz 1 1
  let δ : DualNumber (X.p.obj w) →ₐ[k] DualNumber (X.p.obj w) :=
    { toFun := fun z => z + .inr (D z.fst)
      map_one' := by ext <;> simp [h1]
      map_mul' := fun x y => by
        ext
        · simp
        · simp [hD.leibniz]
          ring
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp; ring
      commutes' := fun x => by
        ext
        · simp
        · simp [Algebra.algebraMap_eq_smul_one, h1] }
  have he (z) : e.symm (e z) = z := e.symm_apply_apply z
  obtain ⟨β, hβ, hiβ⟩ := X.exists_factor i b
    (CommAlgCat.ofHom (((e : _ →ₐ[k] _).comp δ).comp (e.symm : _ →ₐ[k] _))) (by
      ext r
      refine (hbD r).trans (congrArg e ?_)
      change _ = δ (e.symm ((X.p.map i).hom r))
      rw [hi, he]
      simp [δ])
  have hβ' (z) : (X.p.map β).hom (e z) = e (δ z) := by
    rw [hβ]
    exact congrArg (fun z => e (δ z)) (he z)
  have hβq : β ≫ q = q := X.hom_ext_of_factor i (by
    ext x
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [Functor.map_comp]
    change (X.p.map q).hom ((X.p.map β).hom (e z)) = _
    rw [hβ', hq, hq]
    simp [δ]) (by rw [← Category.assoc, hiβ, hb, hiq])
  refine ⟨s, i, b' ≫ β, q, (TrivSqZeroExt.sndHom _ _).restrictScalars k ∘ₗ e.symm.toLinearMap,
    fun x y => ?_, hiq, by rw [Category.assoc, hβq, hb'], fun r => ?_, fun r => ?_⟩
  · obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [← map_mul, hq, hq]
    simp [mul_comm x.snd]
  · simp [hi]
  · rw [Functor.map_comp]
    change (e.symm ((X.p.map β).hom ((X.p.map b').hom r))).snd = _
    rw [hbD', hβ', he]
    simp [δ, add_comm]

omit hi hq hiq in
/-- Multiples of vertical derivations are vertical. -/
theorem IsVertical.smul {D : X.p.obj w →ₗ[k] X.p.obj w} (hD : IsVertical D) (c : k) :
    IsVertical (c • D) := by
  obtain ⟨t, a, b, p, E, hE, ha, hb, hEa, hEb⟩ := hD
  exact ⟨t, a, b, p, c • E, fun x y => by simp [hE x y, smul_add], ha, hb,
    fun r => by simp [hEa], fun r => by simp [hEb]⟩

omit hi hq hiq in
/-- Automorphisms of a point carry vertical derivations to vertical derivations. -/
theorem IsVertical.conj {D : X.p.obj w →ₗ[k] X.p.obj w} (hD : IsVertical D) {g g' : w ⟶ w}
    (h : g' ≫ g = 𝟙 w) :
    IsVertical ((X.p.map g).hom.toLinearMap ∘ₗ D ∘ₗ (X.p.map g').hom.toLinearMap) := by
  obtain ⟨t, a, b, p, E, hE, ha, hb, hEa, hEb⟩ := hD
  refine ⟨t, g' ≫ a, g' ≫ b, p ≫ g, (X.p.map g).hom.toLinearMap ∘ₗ E, fun x y => ?_, ?_, ?_,
    fun r => ?_, fun r => ?_⟩
  · simp [hE x y]
  · rw [Category.assoc, reassoc_of% ha, h]
  · rw [Category.assoc, reassoc_of% hb, h]
  · simp [hEa]
  · simp [hEb]

/-- The vertical derivations of a point. -/
def verticalDerivations (w : X.obj) : Submodule k (Derivation k (X.p.obj w) (X.p.obj w)) where
  carrier := {D | IsVertical (w := w) D}
  add_mem' hD hD' := hD.add hD'
  zero_mem' := ⟨w, 𝟙 w, 𝟙 w, 𝟙 w, 0, zero_mem _, by simp, by simp, fun _ => rfl, fun _ => rfl⟩
  smul_mem' c _ hD := hD.smul c

end Sums

variable {k : Type u} [Field k] [Infinite k] {Y : ClassicalPrestack k} {w : Y.obj} {n : ℕ}

/-- **The homogeneous parts of vertical fields are vertical.** -/
theorem IsVertical.exists_homogeneous (s : Scaling w) (c : CoordinateSystem k (Y.p.obj w) (Fin n))
    {D : Derivation k (Y.p.obj w) (Y.p.obj w)} (hD : IsVertical (w := w) D) (m : ℤ) :
    ∃ D' : Derivation k (Y.p.obj w) (Y.p.obj w), IsVertical (w := w) D' ∧
      ∀ q, ∀ x ∈ s.functionWeight q, D' x ∈ s.functionWeight (q + m) ∧
        D x - D' x ∈ ⨆ (p : ℤ) (_ : p ≠ q + m), s.functionWeight p := by
  let R := Y.p.obj w
  have hpart (r : R) : ∃ f : ℤ →₀ R, (∀ n, f n ∈ s.functionWeight n) ∧ (f.sum fun _ x => x) = r :=
    s.exists_sum_eq (.trivial Y) r
  choose part hw hsum using hpart
  let σ (a : kˣ) : w ⟶ w := s.smul (Units.map (algebraMap k R) a) (𝟙 w)
  have hσ (a : kˣ) {q : ℤ} {x : R} (hx : x ∈ s.functionWeight q) :
      (Y.p.map (σ a)).hom x = (↑(a ^ q) : k) • x := by
    rw [hx, Y.p.map_id, Algebra.smul_def, ← map_zpow]
    rfl
  have hσσ (a : kˣ) : σ a⁻¹ ≫ σ a = 𝟙 w := by
    rw [s.smul_comp, Category.id_comp, ← s.mul_smul]
    refine (congrArg (s.smul · (𝟙 w)) (Units.ext ?_)).trans (s.one_smul _)
    refine (congrArg (· * _) ((Y.p.map (σ a)).hom.commutes _)).trans ((map_mul _ _ _).symm.trans ?_)
    simp
  let E (a : kˣ) : Derivation k R R := Derivation.mk' _ (hD.conj (hσσ a)).leibniz
  have hE (a : kˣ) {q : ℤ} {y : R} (hy : y ∈ s.functionWeight q) :
      E a y = (part (D y)).sum fun p z => (↑(a ^ (p - q)) : k) • z := by
    change (Y.p.map (σ a)).hom (D ((Y.p.map (σ a⁻¹)).hom y)) = _
    rw [hσ a⁻¹ hy, D.map_smul, map_smul]
    nth_rw 1 [← hsum (D y)]
    rw [map_finsuppSum, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun p _ => ?_
    rw [hσ a (hw (D y) p), smul_smul, ← Units.val_mul, inv_zpow', ← zpow_add, neg_add_eq_sub]
  let F : ℤ →₀ Derivation k R R := ∑ i, (part (c.coord i)).sum fun q y =>
    (part (D y)).sum fun p z => Finsupp.single (p - q) (z • c.deriv i)
  have hF (a : kˣ) : (F.sum fun n v => (↑(a ^ n) : k) • v) = E a := by
    let Φ : (ℤ →₀ Derivation k R R) →ₗ[k] Derivation k R R :=
      Finsupp.lsum k fun n => (↑(a ^ n) : k) • LinearMap.id
    change Φ F = _
    rw [c.derivation_eq_sum (E a), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    nth_rw 2 [← hsum (c.coord i)]
    rw [map_finsuppSum, map_finsuppSum, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [hE a (hw _ q), map_finsuppSum, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [Φ, smul_assoc]
  have key {q : ℤ} {x : R} (hx : x ∈ s.functionWeight q) : F m x = part (D x) (q + m) := by
    let ev : Derivation k R R →ₗ[k] R :=
      { toFun := fun d => d x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    let G : ℤ →₀ R := F.mapRange ev (map_zero ev) - (part (D x)).mapDomain (· - q)
    have h := Submodule.mem_of_sum_zpow_smul_mem (⊥ : Submodule k R) (f := G) (fun a => ?_) m
    · have h' := (part (D x)).mapDomain_apply (sub_left_injective (b := q)) (q + m)
      rw [add_sub_cancel_left] at h'
      rw [← h']
      exact sub_eq_zero.1 h
    · let Φ : (ℤ →₀ R) →ₗ[k] R := Finsupp.lsum k fun n => (↑(a ^ n) : k) • LinearMap.id
      have h₁ : Φ (F.mapRange ev (map_zero ev)) = E a x := by
        rw [← hF a]
        refine Eq.trans ?_ (map_finsuppSum ev F _).symm
        refine (Finsupp.sum_mapRange_index fun n => by simp).trans (Finsupp.sum_congr fun n _ => ?_)
        simp
      have h₂ : Φ ((part (D x)).mapDomain (· - q)) = E a x := by
        rw [hE a hx]
        exact Finsupp.sum_mapDomain_index (by simp) (by simp)
      exact (map_sub Φ _ _).trans (sub_eq_zero.2 (h₁.trans h₂.symm))
  refine ⟨F m, (verticalDerivations w).mem_of_sum_zpow_smul_mem (fun a => ?_) m, fun q x hx => ?_⟩
  · rw [hF]
    exact hD.conj (hσσ a)
  · rw [key hx]
    refine ⟨hw _ _, ?_⟩
    nth_rw 1 [← hsum (D x)]
    rw [← Finsupp.add_sum_erase' _ (q + m) _ fun _ => rfl, add_sub_cancel_left]
    refine sum_mem fun p hp => ?_
    have hpm : p ≠ q + m := by
      rintro rfl
      exact Finsupp.mem_support_iff.1 hp Finsupp.erase_same
    rw [Finsupp.erase_ne hpm]
    exact Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem hpm (hw _ p))

end DerivedGeometry.ClassicalPrestack

end
