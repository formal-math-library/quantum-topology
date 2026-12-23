import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Smooth.Basic

/-!
# Split pairs of matrices

The pairs of matrices `x`, `y` with `e x = x`, `y e = y` and `y x = 1`, for an idempotent matrix `e`
over a ring, are represented by a smooth algebra.

## Main definitions and results

* `LanglandsStatement.IsSplit`: the pairs.
* `LanglandsStatement.exists_isSplit`: the universal one.
* `DerivedGeometry.ClassicalPrestack.exists_isSplit`: the same over a point of a prestack.
-/

universe u

open CategoryTheory MvPolynomial

noncomputable section

namespace LanglandsStatement

variable {n m : ℕ}

/-- The pairs of matrices that split an idempotent matrix partly. -/
structure IsSplit {S : Type*} [CommRing S] (e : Matrix (Fin n) (Fin n) S)
    (x : Matrix (Fin n) (Fin m) S) (y : Matrix (Fin m) (Fin n) S) : Prop where
  left : e * x = x
  right : y * e = y
  mul_eq_one : y * x = 1

theorem IsSplit.map {S T : Type*} [CommRing S] [CommRing T] {e : Matrix (Fin n) (Fin n) S}
    {x : Matrix (Fin n) (Fin m) S} {y : Matrix (Fin m) (Fin n) S} (h : IsSplit e x y)
    (φ : S →+* T) : IsSplit (e.map φ) (x.map φ) (y.map φ) where
  left := by rw [← Matrix.map_mul, h.left]
  right := by rw [← Matrix.map_mul, h.right]
  mul_eq_one := by rw [← Matrix.map_mul, h.mul_eq_one, Matrix.map_one _ (map_zero φ) (map_one φ)]

/-- Split pairs lift along extensions by ideals of square zero. -/
theorem IsSplit.exists_lift {S : Type*} [CommRing S] {e : Matrix (Fin n) (Fin n) S} (he : e * e = e)
    {I : Ideal S} (hI : I ^ 2 = ⊥) {x : Matrix (Fin n) (Fin m) (S ⧸ I)}
    {y : Matrix (Fin m) (Fin n) (S ⧸ I)} (h : IsSplit (e.map (Ideal.Quotient.mk I)) x y) :
    ∃ (x' : Matrix (Fin n) (Fin m) S) (y' : Matrix (Fin m) (Fin n) S), IsSplit e x' y' ∧
      x'.map (Ideal.Quotient.mk I) = x ∧ y'.map (Ideal.Quotient.mk I) = y := by
  let q := Ideal.Quotient.mk I
  choose x₀ hx₀ using fun i j => Ideal.Quotient.mk_surjective (x i j)
  choose y₀ hy₀ using fun i j => Ideal.Quotient.mk_surjective (y i j)
  let x₁ : Matrix (Fin n) (Fin m) S := e * .of x₀
  let y₁ : Matrix (Fin m) (Fin n) S := .of y₀ * e
  have hx₁ : x₁.map q = x := by
    rw [Matrix.map_mul, show (Matrix.of x₀).map q = x from Matrix.ext hx₀, h.left]
  have hy₁ : y₁.map q = y := by
    rw [Matrix.map_mul, show (Matrix.of y₀).map q = y from Matrix.ext hy₀, h.right]
  obtain ⟨u, hu⟩ : IsUnit (y₁ * x₁) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h₁ : q (y₁ * x₁).det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, hx₁, hy₁, h.mul_eq_one,
        Matrix.det_one]
    have h₃ : IsNilpotent ((y₁ * x₁).det - 1) :=
      ⟨2, Ideal.mem_bot.1 (hI ▸ Ideal.pow_mem_pow ((Ideal.Quotient.eq (I := I)).1 h₁) 2)⟩
    simpa using h₃.isUnit_add_one
  refine ⟨x₁, (↑u⁻¹ : Matrix _ _ S) * y₁, ⟨?_, ?_, ?_⟩, hx₁, ?_⟩
  · rw [← Matrix.mul_assoc, he]
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, he]
  · rw [Matrix.mul_assoc, ← hu, Units.inv_mul]
  · have h₁ : ((↑u⁻¹ : Matrix (Fin m) (Fin m) S) * (y₁ * x₁)).map q = 1 := by
      rw [← hu, Units.inv_mul, Matrix.map_one _ (map_zero q) (map_one q)]
    rw [Matrix.map_mul, Matrix.map_mul, hx₁, hy₁, h.mul_eq_one, Matrix.mul_one] at h₁
    rw [Matrix.map_mul, h₁, Matrix.one_mul, hy₁]

/-- **The universal split pair** over a smooth algebra. -/
theorem exists_isSplit {A : Type u} [CommRing A] {e : Matrix (Fin n) (Fin n) A} (he : e * e = e)
    (m : ℕ) : ∃ (B : Type u) (_ : CommRing B) (_ : Algebra A B) (x : Matrix (Fin n) (Fin m) B)
      (y : Matrix (Fin m) (Fin n) B), Algebra.Smooth A B ∧ IsSplit (e.map (algebraMap A B)) x y ∧
        ∀ {S : Type u} [CommRing S] [Algebra A S] {x' : Matrix (Fin n) (Fin m) S}
          {y' : Matrix (Fin m) (Fin n) S}, IsSplit (e.map (algebraMap A S)) x' y' →
          ∃! φ : B →ₐ[A] S, x.map φ = x' ∧ y.map φ = y' := by
  let P := MvPolynomial ((Fin n × Fin m) ⊕ (Fin m × Fin n)) A
  let X₀ : Matrix (Fin n) (Fin m) P := .of fun i j => X (.inl (i, j))
  let Y₀ : Matrix (Fin m) (Fin n) P := .of fun i j => X (.inr (i, j))
  let E := e.map (algebraMap A P)
  let s : Set P := (Set.range fun p : Fin n × Fin m => (E * X₀ - X₀) p.1 p.2) ∪
    (Set.range fun p : Fin m × Fin n => (Y₀ * E - Y₀) p.1 p.2) ∪
      Set.range fun p : Fin m × Fin m => (Y₀ * X₀ - 1 : Matrix _ _ P) p.1 p.2
  let I := Ideal.span s
  have hs : s.Finite := ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)
  let q : P →ₐ[A] P ⧸ I := Ideal.Quotient.mkₐ A I
  have hq {a b : ℕ} {M N : Matrix (Fin a) (Fin b) P} (h : ∀ i j, (M - N) i j ∈ s) :
      M.map q = N.map q :=
    Matrix.ext fun i j => (Ideal.Quotient.eq (I := I)).2 (Ideal.subset_span (h i j))
  have hE {S : Type u} [CommRing S] [Algebra A S] (φ : P →ₐ[A] S) :
      E.map φ = e.map (algebraMap A S) := Matrix.ext fun i j => φ.commutes _
  have h₀ : IsSplit (e.map (algebraMap A (P ⧸ I))) (X₀.map q) (Y₀.map q) := by
    rw [← hE q]
    refine ⟨?_, ?_, ?_⟩
    · exact Matrix.map_mul.symm.trans (hq fun i j => .inl (.inl ⟨(i, j), rfl⟩))
    · exact Matrix.map_mul.symm.trans (hq fun i j => .inl (.inr ⟨(i, j), rfl⟩))
    · rw [← Matrix.map_mul, ← Matrix.map_one q (map_zero q) (map_one q)]
      exact hq fun i j => .inr ⟨(i, j), rfl⟩
  have key {S : Type u} [CommRing S] [Algebra A S] {x' : Matrix (Fin n) (Fin m) S}
      {y' : Matrix (Fin m) (Fin n) S} (h : IsSplit (e.map (algebraMap A S)) x' y') :
      ∃! φ : P ⧸ I →ₐ[A] S, (X₀.map q).map φ = x' ∧ (Y₀.map q).map φ = y' := by
    let ψ : P →ₐ[A] S := aeval (Sum.elim (fun p => x' p.1 p.2) fun p => y' p.1 p.2)
    have hX : X₀.map ψ = x' := Matrix.ext fun i j => aeval_X ..
    have hY : Y₀.map ψ = y' := Matrix.ext fun i j => aeval_X ..
    have h₁ {a b : ℕ} {M N : Matrix (Fin a) (Fin b) P} (h : M.map ψ = N.map ψ) (i j) :
        ψ ((M - N) i j) = 0 :=
      (map_sub ψ _ _).trans (sub_eq_zero.2 (congrFun (congrFun h i) j))
    have hψ : ∀ a ∈ I, ψ a = 0 := fun a ha => by
      refine (Ideal.span_le (I := RingHom.ker ψ)).2 ?_ ha
      rintro _ ((⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩) | ⟨⟨i, j⟩, rfl⟩)
      · exact h₁ (by rw [Matrix.map_mul, hX, hE, h.left]) i j
      · exact h₁ (by rw [Matrix.map_mul, hY, hE, h.right]) i j
      · exact h₁ (by rw [Matrix.map_mul, hX, hY, h.mul_eq_one,
          Matrix.map_one ψ (map_zero ψ) (map_one ψ)]) i j
    refine ⟨Ideal.Quotient.liftₐ I ψ hψ, ⟨hX, hY⟩, fun φ hφ => ?_⟩
    refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun p => ?_)
    rcases p with ⟨i, j⟩ | ⟨i, j⟩
    · exact (congrFun (congrFun hφ.1 i) j).trans (congrFun (congrFun hX i) j).symm
    · exact (congrFun (congrFun hφ.2 i) j).trans (congrFun (congrFun hY i) j).symm
  refine ⟨P ⧸ I, inferInstance, inferInstance, X₀.map q, Y₀.map q, ⟨?_, ?_⟩, h₀, key⟩
  · refine Algebra.FormallySmooth.of_comp_surjective fun S _ _ J hJ φ => ?_
    have h₁ : IsSplit ((e.map (algebraMap A S)).map (Ideal.Quotient.mk J)) ((X₀.map q).map φ)
        ((Y₀.map q).map φ) := by
      have h₂ : (e.map (algebraMap A (P ⧸ I))).map φ =
          (e.map (algebraMap A S)).map (Ideal.Quotient.mk J) :=
        Matrix.ext fun i j => φ.commutes _
      exact h₂ ▸ h₀.map φ.toRingHom
    obtain ⟨x', y', h, hx, hy⟩ := h₁.exists_lift
      (Matrix.map_mul.symm.trans (congrArg (Matrix.map · (algebraMap A S)) he)) hJ
    obtain ⟨φ', ⟨rfl, rfl⟩, -⟩ := key h
    exact ⟨φ', (key h₁).unique ⟨hx, hy⟩ ⟨rfl, rfl⟩⟩
  · exact .quotient ⟨hs.toFinset, by simp [I]⟩

end LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack

open LanglandsStatement (IsSplit)

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- **A universal split pair** over a point. -/
theorem exists_isSplit (a : X.obj) {n : ℕ} {e : Matrix (Fin n) (Fin n) (X.p.obj a)}
    (he : e * e = e) (m : ℕ) : ∃ (b : X.obj) (g : a ⟶ b) (x : Matrix (Fin n) (Fin m) (X.p.obj b))
      (y : Matrix (Fin m) (Fin n) (X.p.obj b)), (X.p.map g).hom.toRingHom.Smooth ∧
        IsSplit (e.map (X.p.map g).hom) x y ∧ ∀ {c : X.obj} (f : a ⟶ c)
          {x' : Matrix (Fin n) (Fin m) (X.p.obj c)} {y' : Matrix (Fin m) (Fin n) (X.p.obj c)},
          IsSplit (e.map (X.p.map f).hom) x' y' →
          ∃! h : b ⟶ c, g ≫ h = f ∧ x.map (X.p.map h).hom = x' ∧ y.map (X.p.map h).hom = y' := by
  obtain ⟨B, _, _, x, y, hB, hxy, hu⟩ := LanglandsStatement.exists_isSplit he m
  let _ : Algebra k B := ((algebraMap (X.p.obj a) B).comp (algebraMap k (X.p.obj a))).toAlgebra
  have : IsScalarTower k (X.p.obj a) B := .of_algebraMap_eq fun _ => rfl
  obtain ⟨b, g, i, hg⟩ := X.exists_lift_iso a (S := .of k B)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) B))
  have hgi : ((X.p.map g).hom : X.p.obj a → X.p.obj b) = i.hom.hom ∘ algebraMap (X.p.obj a) B := by
    rw [hg]
    rfl
  have hi (r : B) : i.inv.hom (i.hom.hom r) = r := congrArg (fun f => f.hom r) i.hom_inv_id
  refine ⟨b, g, x.map i.hom.hom, y.map i.hom.hom, ?_, ?_, fun {c} f x' y' h => ?_⟩
  · have h := RingHom.Smooth.respectsIso.1 _ (CommAlgCat.algEquivOfIso i).toRingEquiv
      (RingHom.smooth_algebraMap.2 hB)
    rw [hg]
    exact h
  · rw [hgi, ← Matrix.map_map]
    exact hxy.map i.hom.hom.toRingHom
  · let _ : Algebra (X.p.obj a) (X.p.obj c) := (X.p.map f).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj a) (X.p.obj c) :=
      .of_algebraMap_eq fun r => ((X.p.map f).hom.commutes r).symm
    obtain ⟨φ, ⟨hx, hy⟩, hφ⟩ := hu (S := X.p.obj c) h
    let w : X.p.obj b ⟶ X.p.obj c := i.inv ≫ CommAlgCat.ofHom (φ.restrictScalars k)
    have hw (r : B) : w.hom (i.hom.hom r) = φ r := congrArg φ (hi r)
    obtain ⟨t, ⟨ht, htf⟩, hu'⟩ := X.existsUnique_factor g f w (by
      ext r
      exact (congrArg w.hom (congrFun hgi r)).trans ((hw _).trans (φ.commutes r)))
    have hm {p q : ℕ} (z : Matrix (Fin p) (Fin q) B) :
        (z.map i.hom.hom).map (X.p.map t).hom = z.map φ := by
      rw [ht]
      exact Matrix.ext fun s j => hw _
    refine ⟨t, ⟨htf, (hm x).trans hx, (hm y).trans hy⟩, fun t' h' => hu' t' ⟨?_, h'.1⟩⟩
    let φ' : B →ₐ[X.p.obj a] X.p.obj c :=
      { ((X.p.map t').hom.comp i.hom.hom).toRingHom with
        commutes' := fun r => by
          have h₁ : X.p.map g ≫ X.p.map t' = X.p.map f := by rw [← Functor.map_comp, h'.1]
          exact (congrArg (X.p.map t').hom (congrFun hgi r)).symm.trans
            (congrArg (fun f => f.hom r) h₁) }
    have h₂ := hφ φ' ⟨h'.2.1, h'.2.2⟩
    rw [← cancel_epi i.hom]
    ext r
    exact (congrArg (fun f : B →ₐ[X.p.obj a] X.p.obj c => f r) h₂).trans (hw r).symm

end DerivedGeometry.ClassicalPrestack

end
