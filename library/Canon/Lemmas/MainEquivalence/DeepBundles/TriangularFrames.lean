import Canon.Lemmas.MainEquivalence.DeepBundles.FirstCohomology
import Canon.Lemmas.MainEquivalence.Reduction.TriangularCohomology

/-!
# Frames of the first cohomology of a triangular bundle

Let the torsors of a group over the two charts of a curve and over the overlap have reductions to a
subgroup, and let a representation have a triangular matrix with the diagonal blocks of a
representation that agrees with it on the subgroup.  If the first cohomology of the bundle of the
diagonal blocks has a frame, then so has that of the bundle of the representation.

On the charts and on the overlap the sections of the two bundles are isomorphic, so that the Čech
map of the bundle is that of the diagonal blocks, which keeps degrees, plus a map that raises
degrees.

## Main definitions

* `LanglandsSpectral.IsTriangular.part`: the part of a section of the diagonal blocks in one degree.

## Main results

* `LinearMap.exists_bijective_coprod_of_graded`: bases of the cokernels of maps that differ by one
  that raises degrees.
* `LanglandsSpectral.IsTriangular.exists_rowsEquiv`: sections over an affine scheme.
* `LanglandsSpectral.IsTriangular.exists_isCohomologyFrame`
-/

noncomputable section

universe u

open HopfAlgebra ClassicalLanglands.BunG RightComodule.IsAlgebraCoaction
open ClassicalLanglands.Picard (TwoChartCurve)
open MainEquivalence (IsCohomologyFrame cechBase_zero_apply)
open scoped TensorProduct

/-- Let `g` keep the degrees of two graded modules, and let `f` be the sum of `g` and a map that
raises degrees, up to isomorphisms of the modules.  If `g` is injective and its cokernel has a
basis, then so has `f`. -/
theorem LinearMap.exists_bijective_coprod_of_graded {R M N M' N' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {p : ℕ → M →ₗ[R] M} {q : ℕ → N →ₗ[R] N} {t : ℕ}
    (hq₁ : ∀ w, ∑ n ∈ Finset.range t, q n w = w)
    (hq₂ : ∀ n m w, q n (q m w) = if n = m then q m w else 0) {g : M →ₗ[R] N}
    (hg : ∀ n x, q n (g x) = g (p n x)) (φ : M ≃ₗ[R] M') (ψ : N ≃ₗ[R] N') {f : M' →ₗ[R] N'}
    (hf : ∀ n j, j ≤ n → ∀ x, q j (ψ.symm (f (φ (p n x)))) = q j (g (p n x))) {a : ℕ}
    {b : Fin a → N} (hb : Function.Bijective (g.coprod (Fintype.linearCombination R b))) :
    ∃ b' : Fin a → N', Function.Bijective (f.coprod (Fintype.linearCombination R b')) := by
  let e := LinearEquiv.ofBijective _ hb
  let c := Fintype.linearCombination R b
  let r : N →ₗ[R] Fin a → R := LinearMap.snd R M (Fin a → R) ∘ₗ e.symm
  have hr (x y) : r (g x + c y) = y := congrArg Prod.snd (e.symm_apply_apply (x, y))
  have hr₀ (x) : r (g x) = 0 := by simpa using hr x 0
  have hrb (y) : r (c y) = y := by simpa using hr 0 y
  have hw (w) : ∃ x, w = g x + c (r w) := ⟨(e.symm w).1, (e.apply_symm_apply w).symm⟩
  have hβ (n w) : r (q n (c (r w))) = r (q n w) := by
    obtain ⟨x, hx⟩ := hw w
    conv_rhs => rw [hx, map_add, map_add, hg, hr₀, zero_add]
  let s : (Fin a → R) →ₗ[R] N := ∑ n ∈ Finset.range t, q n ∘ₗ c ∘ₗ r ∘ₗ q n ∘ₗ c
  have hs (y) : s y = ∑ n ∈ Finset.range t, q n (c (r (q n (c y)))) := by
    simp [s, LinearMap.sum_apply]
  have hrs (y) : r (s y) = y := by
    rw [hs, map_sum]
    simp only [hβ, hq₂, if_true]
    rw [← map_sum, hq₁, hrb]
  have hqs (m y) : q m (s y) = s (r (q m (c y))) := by
    rw [hs, hs, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hβ, hq₂, hq₂]
    split_ifs with h h' h'
    · rw [h]
    · exact absurd h.symm h'
    · exact absurd h'.symm h
    · simp
  have hF : Function.Bijective (g.coprod s) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun z hz ↦ ?_, fun w ↦ ?_⟩
    · have hz : g z.1 + s z.2 = 0 := hz
      have h₂ : z.2 = 0 := by simpa [hr₀, hrs] using congrArg r hz
      rw [h₂, map_zero, add_zero] at hz
      exact hb.1 (show g.coprod c z = g.coprod c 0 by simp [h₂, hz])
    · obtain ⟨x, hx⟩ := hw (w - s (r w))
      refine ⟨(x, r w), ?_⟩
      rw [map_sub, hrs, sub_self, map_zero, add_zero] at hx
      rw [LinearMap.coprod_apply, ← hx, sub_add_cancel]
  let F := LinearEquiv.ofBijective _ hF
  let X : N →ₗ[R] M := LinearMap.fst R M (Fin a → R) ∘ₗ F.symm
  have hX (n w) : X (q n w) = p n (X w) := by
    obtain ⟨z, rfl⟩ := F.surjective w
    have h : q n (F z) = F (p n z.1, r (q n (c z.2))) := by
      show q n (g z.1 + s z.2) = g (p n z.1) + s (r (q n (c z.2)))
      rw [map_add, hg, hqs]
    rw [h]
    simp [X]
  let f' : M →ₗ[R] N := ψ.symm.toLinearMap ∘ₗ f ∘ₗ φ.toLinearMap
  let K : Module.End R N := (f' - g) ∘ₗ X
  have hK {n j} (h : j ≤ n) (w) : q j (K (q n w)) = 0 := by
    show q j ((f' - g) (X (q n w))) = 0
    rw [hX, LinearMap.sub_apply, map_sub, sub_eq_zero]
    exact hf n j h (X w)
  have hK' (m) : ∀ j < m, ∀ w, q j ((K ^ m) w) = 0 := by
    induction m with
    | zero => exact fun j hj ↦ absurd hj (Nat.not_lt_zero j)
    | succ m ih =>
      intro j hj w
      rw [pow_succ', Module.End.mul_apply, ← hq₁ ((K ^ m) w), map_sum, map_sum]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rcases lt_or_ge n j with h | h
      · rw [ih n (by omega), map_zero, map_zero]
      · exact hK h _
  have hu : IsUnit (1 + K) := IsNilpotent.isUnit_one_add ⟨t, LinearMap.ext fun w ↦ by
    rw [← hq₁ ((K ^ t) w)]
    exact Finset.sum_eq_zero fun j hj ↦ hK' t j (Finset.mem_range.1 hj) w⟩
  have h : ⇑(f'.coprod s) = ⇑(1 + K) ∘ F := funext fun z ↦ by
    show f' z.1 + s z.2 = F z + (f' - g) (X (F z))
    rw [show X (F z) = z.1 by simp [X]]
    show _ = (g z.1 + s z.2) + (f' z.1 - g z.1)
    abel
  have hs' : Function.Bijective (f'.coprod s) :=
    h ▸ ((Module.End.isUnit_iff _).1 hu).comp F.bijective
  refine ⟨fun j ↦ ψ (s (Pi.single j 1)), ?_⟩
  have h₂ : Fintype.linearCombination R (fun j ↦ ψ (s (Pi.single j 1))) = ψ ∘ₗ s :=
    (Pi.basisFun R (Fin a)).ext fun j ↦ by simp
  have h₃ : ⇑(f.coprod (ψ.toLinearMap ∘ₗ s)) =
      ψ ∘ f'.coprod s ∘ φ.symm.prodCongr (.refl R (Fin a → R)) := funext fun z ↦ by simp [f']
  rw [h₂, h₃]
  exact ψ.bijective.comp (hs'.comp (LinearEquiv.bijective _))

namespace LanglandsSpectral

variable {k K L : Type u} [Field k] [CommRing K] [HopfAlgebra k K] [CommRing L] [HopfAlgebra k L]
  {i : K →ₐc[k] L} {m : ℕ} {deg : Fin m → ℕ} {d e : Fin m → Fin m → K}
  (h : IsTriangular i deg d e)
include h

/-- **Sections of a triangular bundle over an affine scheme** are those of the diagonal blocks, and
the isomorphism keeps the entries of the least degree. -/
theorem IsTriangular.exists_rowsEquiv {B : Type u} [CommRing B] [Algebra k B]
    {E : AffineTorsor k K B} {W : AffineTorsor k L B} (σ : HomAlong i (AlgHom.id k B) E W) :
    ∃ φ : E.rows e ≃ₗ[B] E.rows d,
      (∀ (u : E.rows e) j, (∀ a, deg a < deg j → (u : Fin m → E.A) a = 0) →
        (φ u : Fin m → E.A) j = (u : Fin m → E.A) j) ∧
      ∀ (v : E.rows d) j, (∀ a, deg a < deg j → (v : Fin m → E.A) a = 0) →
        (φ.symm v : Fin m → E.A) j = (v : Fin m → E.A) j := by
  let φ : E.rows e ≃ₗ[B] E.rows d :=
    .ofBijective (σ.mapRows (c := e)) (σ.bijective_mapRows h.isComatrix_diagonal) ≪≫ₗ
      .ofEq _ _ (congrArg W.rows (funext₂ fun a b ↦ (h.map_eq a b).symm)) ≪≫ₗ
      (LinearEquiv.ofBijective (σ.mapRows (c := d)) (σ.bijective_mapRows h.isComatrix)).symm
  have hφ (u : E.rows e) (j) :
      σ.toAlgHom ((φ u : Fin m → E.A) j) = σ.toAlgHom ((u : Fin m → E.A) j) :=
    congrFun (congrArg Subtype.val (LinearEquiv.apply_symm_apply
      (LinearEquiv.ofBijective (σ.mapRows (c := d)) (σ.bijective_mapRows h.isComatrix)) _)) j
  have key (u : E.rows e) (j) (hj : ∀ a, deg a < deg j → σ.toAlgHom ((u : Fin m → E.A) a) = 0) :
      (φ u : Fin m → E.A) j = (u : Fin m → E.A) j := by
    refine σ.injective_shearHom ?_
    rw [σ.shearHom_apply, σ.shearHom_apply, (mem_equivariantRows _ _).1 (φ u).2,
      (mem_equivariantRows _ _).1 u.2, map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, hφ]
    rcases lt_trichotomy (deg a) (deg j) with ha | ha | ha
    · rw [hj a ha, TensorProduct.zero_tmul, TensorProduct.zero_tmul]
    · rw [h.eq_of_eq ha]
    · rw [h.eq_zero_of_lt ha, h.eq_zero_of_ne ha.ne']
  refine ⟨φ, fun u j hj ↦ key u j fun a ha ↦ by rw [hj a ha, map_zero], fun v j hj ↦ ?_⟩
  have := key (φ.symm v) j fun a ha ↦ by rw [← hφ, φ.apply_symm_apply, hj a ha, map_zero]
  rw [← this, φ.apply_symm_apply]

/-- The part of the sections of the diagonal blocks in one degree. -/
def IsTriangular.part {B : Type u} [CommRing B] [Algebra k B] (E : AffineTorsor k K B) (n : ℕ) :
    Module.End B (E.rows e) where
  toFun v := ⟨fun j ↦ if deg j = n then (v : Fin m → E.A) j else 0, h.part_mem_rows E v.2 n⟩
  map_add' v w := Subtype.ext (funext fun j ↦ by
    show ite _ ((v : Fin m → E.A) j + (w : Fin m → E.A) j) 0 = ite _ _ _ + ite _ _ _
    split_ifs
    exacts [rfl, (add_zero _).symm])
  map_smul' b v := Subtype.ext (funext fun j ↦ by
    show ite _ (b • (v : Fin m → E.A) j) 0 = b • ite _ _ _
    split_ifs
    exacts [rfl, (smul_zero b).symm])

/-- A section of the diagonal blocks is the sum of its parts. -/
theorem IsTriangular.sum_part {B : Type u} [CommRing B] [Algebra k B] (E : AffineTorsor k K B)
    (v : E.rows e) : ∑ n ∈ Finset.range (Finset.univ.sup deg + 1), h.part E n v = v := by
  refine Subtype.ext (funext fun j ↦ ?_)
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  show ∑ n ∈ _, ite (deg j = n) ((v : Fin m → E.A) j) 0 = _
  rw [Finset.sum_ite_eq, if_pos]
  exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j)))

/-- Parts of the parts of a section of the diagonal blocks. -/
theorem IsTriangular.part_part {B : Type u} [CommRing B] [Algebra k B] (E : AffineTorsor k K B)
    (n n' : ℕ) (v : E.rows e) :
    h.part E n (h.part E n' v) = if n = n' then h.part E n' v else 0 := by
  refine Subtype.ext (funext fun j ↦ ?_)
  rcases eq_or_ne n n' with rfl | hn
  · rw [if_pos rfl]
    show ite _ (ite _ _ _) _ = ite _ _ _
    split_ifs <;> rfl
  · rw [if_neg hn]
    show ite _ (ite _ _ _) _ = _
    split_ifs with h₁ h₂
    exacts [absurd (h₁.symm.trans h₂) hn, rfl, rfl]

attribute [local instance] AffineTorsor.rowsModule

variable {R : Type u} [CommRing R] [Algebra k R] {C : TwoChartCurve k} {E : TwoChartTorsor K C R}

omit h in
/-- The entries of the Čech map. -/
theorem cechBase_zero_entry {c : Fin m → Fin m → K} (x : E.P₀.rows c × E.P₁.rows c) (j : Fin m) :
    (E.cechBase c 0 x : Fin m → E.P.A) j = E.ι₀.toAlgHom ((x.1 : Fin m → E.P₀.A) j) -
      E.ι₁.toAlgHom ((x.2 : Fin m → E.P₁.A) j) := by
  rw [cechBase_zero_apply]
  rfl

/-- The Čech map of the diagonal blocks keeps degrees. -/
theorem IsTriangular.part_cechBase (n : ℕ) (x : E.P₀.rows e × E.P₁.rows e) :
    h.part E.P n (E.cechBase e 0 x) = E.cechBase e 0 (h.part E.P₀ n x.1, h.part E.P₁ n x.2) := by
  refine Subtype.ext (funext fun j ↦ ?_)
  rw [cechBase_zero_entry]
  show ite _ _ _ = E.ι₀.toAlgHom (ite _ _ _) - E.ι₁.toAlgHom (ite _ _ _)
  split_ifs
  exacts [cechBase_zero_entry x j, by rw [map_zero, map_zero, sub_zero]]

/-- The Čech map of the bundle raises degrees but for that of the diagonal blocks. -/
theorem IsTriangular.part_symm_cechBase {φ₀ : E.P₀.rows e ≃ₗ[R ⊗[k] C.A₀] E.P₀.rows d}
    {φ₁ : E.P₁.rows e ≃ₗ[R ⊗[k] C.A₁] E.P₁.rows d} {ψ : E.P.rows e ≃ₗ[R ⊗[k] C.A] E.P.rows d}
    (h₀ : ∀ (u : E.P₀.rows e) j, (∀ a, deg a < deg j → (u : Fin m → E.P₀.A) a = 0) →
      (φ₀ u : Fin m → E.P₀.A) j = (u : Fin m → E.P₀.A) j)
    (h₁ : ∀ (u : E.P₁.rows e) j, (∀ a, deg a < deg j → (u : Fin m → E.P₁.A) a = 0) →
      (φ₁ u : Fin m → E.P₁.A) j = (u : Fin m → E.P₁.A) j)
    (hψ : ∀ (v : E.P.rows d) j, (∀ a, deg a < deg j → (v : Fin m → E.P.A) a = 0) →
      (ψ.symm v : Fin m → E.P.A) j = (v : Fin m → E.P.A) j) (n n' : ℕ) (hn : n' ≤ n)
    (x : E.P₀.rows e × E.P₁.rows e) :
    h.part E.P n' (ψ.symm (E.cechBase d 0 (φ₀ (h.part E.P₀ n x.1), φ₁ (h.part E.P₁ n x.2)))) =
      h.part E.P n' (E.cechBase e 0 (h.part E.P₀ n x.1, h.part E.P₁ n x.2)) := by
  have key (j) (hj : deg j ≤ n) : (E.cechBase d 0 (φ₀ (h.part E.P₀ n x.1),
      φ₁ (h.part E.P₁ n x.2)) : Fin m → E.P.A) j =
        (E.cechBase e 0 (h.part E.P₀ n x.1, h.part E.P₁ n x.2) : Fin m → E.P.A) j := by
    rw [cechBase_zero_entry, cechBase_zero_entry, h₀ _ j fun a ha ↦ if_neg (by omega),
      h₁ _ j fun a ha ↦ if_neg (by omega)]
  have hz (j) (hj : deg j < n) : (E.cechBase e 0 (h.part E.P₀ n x.1, h.part E.P₁ n x.2) :
      Fin m → E.P.A) j = 0 := by
    rw [← h.part_cechBase]
    exact if_neg hj.ne
  refine Subtype.ext (funext fun j ↦ ?_)
  show ite _ _ _ = ite _ _ _
  split_ifs with hj
  · rw [hψ _ j fun a ha ↦ by rw [key a (by omega), hz a (by omega)], key j (by omega)]
  · rfl

/-- **Frames of the first cohomology of a triangular bundle** from those of its diagonal blocks. -/
theorem IsTriangular.exists_isCohomologyFrame {W₀ : AffineTorsor k L (R ⊗[k] C.A₀)}
    {W₁ : AffineTorsor k L (R ⊗[k] C.A₁)} {W : AffineTorsor k L (R ⊗[k] C.A)}
    (σ₀ : HomAlong i (AlgHom.id k _) E.P₀ W₀) (σ₁ : HomAlong i (AlgHom.id k _) E.P₁ W₁)
    (σ : HomAlong i (AlgHom.id k _) E.P W) {a : ℕ} {b : Fin a → E.P.rows e}
    (hb : IsCohomologyFrame E e b) : ∃ b' : Fin a → E.P.rows d, IsCohomologyFrame E d b' := by
  obtain ⟨φ₀, h₀, -⟩ := h.exists_rowsEquiv σ₀
  obtain ⟨φ₁, h₁, -⟩ := h.exists_rowsEquiv σ₁
  obtain ⟨ψ, -, hψ⟩ := h.exists_rowsEquiv σ
  have t₀ (c : Fin m → Fin m → K) := E.P₀.isScalarTower_rows (c := c)
  have t₁ (c : Fin m → Fin m → K) := E.P₁.isScalarTower_rows (c := c)
  have t₂ (c : Fin m → Fin m → K) := E.P.isScalarTower_rows (c := c)
  exact LinearMap.exists_bijective_coprod_of_graded
    (p := fun n ↦ ((h.part E.P₀ n).restrictScalars R).prodMap ((h.part E.P₁ n).restrictScalars R))
    (q := fun n ↦ (h.part E.P n).restrictScalars R) (h.sum_part E.P) (h.part_part E.P)
    h.part_cechBase ((φ₀.restrictScalars R).prodCongr (φ₁.restrictScalars R))
    (ψ.restrictScalars R) (h.part_symm_cechBase h₀ h₁ hψ) hb

end LanglandsSpectral

end
