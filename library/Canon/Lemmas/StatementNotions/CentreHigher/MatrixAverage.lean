import Canon.Lemmas.ShortProofs.GoodLocus.CharacterVariety

/-!
# Averages of matrices over a linearly reductive group

A space of matrices that is kept by the products with the matrices of a linearly reductive group,
and is spanned by some of them, has a right unit: the average of the conjugates of a projection.

## Main results

* `StatementNotions.CentreHigher.exists_mem_forall_mul_eq`
-/

noncomputable section

open AffineGroup Coalgebra HopfAlgebra TensorProduct ShortProofs.GoodLocus

namespace StatementNotions.CentreHigher

variable {k H ι R : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [Fintype ι] [DecidableEq ι]

/-- A linear form on matrices, on matrices over an algebra. -/
def extendForm (l : Matrix ι ι k →ₗ[k] k) : Matrix ι ι R →ₗ[k] R where
  toFun B := ∑ a, ∑ b, l (Matrix.single a b 1) • B a b
  map_add' B B' := by simp [Finset.sum_add_distrib]
  map_smul' c B := by simp [Finset.smul_sum, smul_comm c]

theorem apply_extendForm (l : Matrix ι ι k →ₗ[k] k) (B : Matrix ι ι R) (ν : R →ₗ[k] k) :
    ν (extendForm l B) = l (B.map ν) := by
  have h : B.map ν = ∑ a, ∑ b, ν (B a b) • Matrix.single a b (1 : k) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (B.map ν)]
    simp [Matrix.smul_single]
  rw [h]
  simp only [extendForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, smul_eq_mul, mul_comm]

/-- A linear map of matrices, on matrices over an algebra. -/
def extendMap (p : Matrix ι ι k →ₗ[k] Matrix ι ι k) : Matrix ι ι R →ₗ[k] Matrix ι ι R where
  toFun B := Matrix.of fun i j => extendForm (Matrix.entryLinearMap k k i j ∘ₗ p) B
  map_add' B B' := Matrix.ext fun _ _ => (extendForm _).map_add B B'
  map_smul' c B := Matrix.ext fun _ _ => (extendForm _).map_smul c B

theorem map_extendMap (p : Matrix ι ι k →ₗ[k] Matrix ι ι k) (B : Matrix ι ι R) (ν : R →ₗ[k] k) :
    (extendMap p B).map ν = p (B.map ν) := by
  ext i j
  exact apply_extendForm (Matrix.entryLinearMap k k i j ∘ₗ p) B ν

variable [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] {μ : H →ₗ[k] k}
  (hμ : RightComodule.IsNormalizedIntegral μ)

include hμ in
/-- Integrals are invariant under translation. -/
theorem integral_eq_of_translate {f f' : H} (g : Points k H k)
    (h : ∀ x : Points k H k, x.hom f' = (g * x).hom f) : μ f' = μ f := by
  let T : H →ₗ[k] H := (TensorProduct.lid k H).toLinearMap ∘ₗ g.hom.toLinearMap.rTensor H ∘ₗ comul
  have h1 : f' = T f := ext_points (k := k) fun x => by
    have h3 (z : H ⊗[k] H) :
        Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g.hom x.hom z) =
          x.hom (TensorProduct.lid k H (g.hom.toLinearMap.rTensor H z)) := by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp
      | add u v hu hv => simp only [map_add, hu, hv]
    exact (h x).trans (h3 _)
  have h2 (z : H ⊗[k] H) : μ (TensorProduct.lid k H (g.hom.toLinearMap.rTensor H z)) =
      g.hom (TensorProduct.rid k H (μ.lTensor H z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp [mul_comm]
    | add u v hu hv => simp only [map_add, hu, hv]
  rw [h1]
  refine (h2 _).trans ?_
  rw [hμ.contract, map_smul, map_one, smul_eq_mul, mul_one]

/-- The functions `x ↦ m(x) p(m(x)⁻¹ a)`. -/
def conjugateMap (m : Matrix ι ι H) (p : Matrix ι ι k →ₗ[k] Matrix ι ι k) :
    Matrix ι ι k →ₗ[k] Matrix ι ι H where
  toFun a := m * extendMap p (m.map (antipode k) * a.map (algebraMap k H))
  map_add' a b := by simp [Matrix.map_add, mul_add]
  map_smul' c a := by
    have h : (c • a).map (algebraMap k H) = c • a.map (algebraMap k H) :=
      Matrix.ext fun i j => (Algebra.linearMap k H).map_smul c (a i j)
    simp [h]

omit [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] in
theorem map_conjugateMap (m : Matrix ι ι H) (p : Matrix ι ι k →ₗ[k] Matrix ι ι k) (a : Matrix ι ι k)
    (x : Points k H k) :
    (conjugateMap m p a).map x.hom = m.map x.hom * p (m.map x⁻¹.hom * a) := by
  have h1 := map_extendMap p (m.map (antipode k) * a.map (algebraMap k H)) x.hom.toLinearMap
  have h2 : (m.map (antipode k) * a.map (algebraMap k H)).map x.hom = m.map x⁻¹.hom * a := by
    rw [Matrix.map_mul]
    congr 1
    ext i j
    simp
  refine (Matrix.map_mul (f := x.hom)).trans (congrArg (m.map x.hom * ·) (h1.trans ?_))
  exact congrArg p h2

variable {m : Matrix ι ι H}
  (hm : ∀ x y : Points k H k, m.map (x * y).hom = m.map x.hom * m.map y.hom)
  (hm1 : m.map (1 : Points k H k).hom = 1)

include hμ hm hm1 in
/-- **Left ideals have a right unit**, for matrices spanned by a linearly reductive group. -/
theorem exists_mem_forall_mul_eq {L : Submodule k (Matrix ι ι k)}
    (hL : ∀ x : Points k H k, ∀ u ∈ L, m.map x.hom * u ∈ L)
    (hs : ∀ u ∈ L, u ∈ Submodule.span k (Set.range fun x : Points k H k => m.map x.hom)) :
    ∃ f ∈ L, ∀ u ∈ L, u * f = u := by
  have hinv (x : Points k H k) : m.map x.hom * m.map x⁻¹.hom = 1 := by
    rw [← hm, mul_inv_cancel, hm1]
  obtain ⟨q, hq⟩ := LinearMap.exists_extend (p := L) LinearMap.id
  let p := L.subtype ∘ₗ q
  have hp (u : Matrix ι ι k) (hu : u ∈ L) : p u = u :=
    congrArg Subtype.val (LinearMap.congr_fun hq ⟨u, hu⟩)
  have hext {F F' : Matrix ι ι H} (h : ∀ x : Points k H k, F.map x.hom = F'.map x.hom) : F = F' :=
    Matrix.ext fun i j => ext_points (k := k) fun x => congrFun (congrFun (h x) i) j
  -- the average lies in the ideal
  have h1 (a : Matrix ι ι k) : (conjugateMap m p a).map μ ∈ L := by
    have h : extendMap p (conjugateMap m p a) = conjugateMap m p a := hext fun x => by
      refine (map_extendMap p _ x.hom.toLinearMap).trans (hp _ ?_)
      change (conjugateMap m p a).map x.hom ∈ L
      rw [map_conjugateMap]
      exact hL x _ (q _).2
    rw [← h, map_extendMap]
    exact (q _).2
  -- it is the identity on the ideal
  have h2 (u : Matrix ι ι k) (hu : u ∈ L) : (conjugateMap m p u).map μ = u := by
    have h : conjugateMap m p u = u.map (algebraMap k H) := hext fun x => by
      rw [map_conjugateMap, hp _ (hL _ _ hu), ← mul_assoc, hinv, one_mul]
      ext i j
      simp
    rw [h]
    ext i j
    simp [Algebra.algebraMap_eq_smul_one, hμ.map_one]
  -- it commutes with the group
  have h3 (u : Matrix ι ι k)
      (hu : u ∈ Submodule.span k (Set.range fun x : Points k H k => m.map x.hom)) :
      u * (conjugateMap m p 1).map μ = (conjugateMap m p u).map μ := by
    refine LinearMap.eqOn_span (f := LinearMap.mulRight k ((conjugateMap m p 1).map μ))
      (g := μ.mapMatrix ∘ₗ conjugateMap m p) ?_ hu
    rintro _ ⟨g, rfl⟩
    ext i j
    change ∑ l, g.hom (m i l) * μ (conjugateMap m p 1 l j) =
      μ (conjugateMap m p (m.map g.hom) i j)
    have h (x : Points k H k) : x.hom (∑ l, g.hom (m i l) • conjugateMap m p 1 l j) =
        (g * x).hom (conjugateMap m p (m.map g.hom) i j) := by
      have e := congrFun (congrFun (map_conjugateMap m p (m.map g.hom) (g * x)) i) j
      have e' (l : ι) := congrFun (congrFun (map_conjugateMap m p 1 x) l) j
      simp only [Matrix.map_apply] at e e'
      rw [e, map_sum]
      simp only [map_smul, e', smul_eq_mul]
      rw [mul_inv_rev, ← hm, inv_mul_cancel_right, hm, mul_one, mul_assoc]
      rfl
    rw [← integral_eq_of_translate hμ g h, map_sum]
    simp only [map_smul, smul_eq_mul]
  exact ⟨_, h1 1, fun u hu => (h3 u (hs u hu)).trans (h2 u hu)⟩

end StatementNotions.CentreHigher
