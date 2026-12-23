/-
The quantum Frobenius of a character variety is injective.
-/
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.SurfaceModel
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.ClassicalDetection
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The quantum Frobenius of a framed character variety is injective

A tuple of elements of `U(𝔤)` is a functional on `O(G ^ (2 g))`, and these functionals separate
the functions.  Each is the composite of the Frobenius map, after the inversion of the points
`y_n`, with a functional on the moduli algebra.

* `ShortProofs.CharacterVariety.Model.injective_of_isFrobeniusMap`: the injectivity.
-/

open CategoryTheory TensorProduct QuantumGroup ChainFactorization AffineGroup
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

-- the module structures of `O(G)` agree only after unfolding its ring structure
set_option backward.isDefEq.respectTransparency false

namespace ShortProofs.CharacterVariety.Model

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ}

/-- The value of a function on `G` at an element of `U(𝔤)`. -/
def valueAt : G.envelopingAlgebra ℂ →ₗ[ℂ] ClassicalFunctions G →ₗ[ℂ] ℂ :=
  LinearMap.flip
    { toFun := fun f => f.1.ofConv
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem valueAt_coeff (a : G.envelopingAlgebra ℂ) (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]
    (v : V.V) (φ : Module.Dual ℂ V.V) :
    valueAt a (ClassicalFunctions.coeff V v φ) = φ (V.ρ a v) :=
  rfl

/-- A functional on a space of finitely many functions is the value at an element. -/
theorem exists_valueAt_eq (M : Submodule ℂ (ClassicalFunctions G)) [Module.Finite ℂ M]
    (φ : Module.Dual ℂ M) : ∃ a, ∀ f : M, valueAt a f.1 = φ f := by
  let L : G.envelopingAlgebra ℂ →ₗ[ℂ] Module.Dual ℂ M := M.subtype.dualMap ∘ₗ valueAt
  have h : Function.Surjective L := by
    refine LinearMap.flip_injective_iff₂.1 fun f f' hff' => Subtype.ext (Subtype.ext ?_)
    exact WithConv.ext (LinearMap.ext fun a => LinearMap.congr_fun hff' a)
  obtain ⟨a, ha⟩ := h φ
  exact ⟨a, fun f => LinearMap.congr_fun ha f⟩

variable (G) in
/-- The coefficients of representations contain a basis of `O(G)`. -/
theorem exists_basis_coeff :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (ClassicalFunctions G)),
      ∀ i, ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V) (v : V.V)
        (φ : Module.Dual ℂ V.V), b i = ClassicalFunctions.coeff V v φ := by
  let s : Set (ClassicalFunctions G) := {f | ∃ (V : ClassicalRep G ℂ) (_ : Module.Finite ℂ V.V)
    (v : V.V) (φ : Module.Dual ℂ V.V), f = ClassicalFunctions.coeff V v φ}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rintro ⟨f, hf⟩ -
    suffices h : ∀ g ∈ Hopf.FDRep.coeffSpan (isGroupRep G),
        ∃ g' ∈ Submodule.span ℂ s, g'.1 = g by
      obtain ⟨g', hg', he⟩ := h f hf
      exact (Subtype.ext he : g' = ⟨f, hf⟩) ▸ hg'
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨M, hM, v, φ, rfl⟩ := hg
      have : Module.Finite ℂ (toClassicalRep G M hM).V := inferInstanceAs (Module.Finite ℂ M.V)
      exact ⟨ClassicalFunctions.coeff (toClassicalRep G M hM) v φ,
        Submodule.subset_span ⟨_, this, v, φ, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact ⟨x' + y', add_mem hx' hy', rfl⟩
    | smul c x _ hx =>
      obtain ⟨x', hx', rfl⟩ := hx
      exact ⟨c • x', Submodule.smul_mem _ c hx', rfl⟩
  exact ⟨_, Module.Basis.ofSpan hs,
    fun i => Module.Basis.ofSpan_subset hs (Set.mem_range_self i)⟩

variable {g : ℕ}

/-- The place of a generator in the order of the loops. -/
def placeEquiv : Fin (2 * g) ≃ Fin g ⊕ Fin g where
  toFun p := if p.val % 2 = 0 then .inl ⟨p.val / 2, by omega⟩ else .inr ⟨p.val / 2, by omega⟩
  invFun := Sum.elim (fun n => ⟨2 * n.val, by omega⟩) fun n => ⟨2 * n.val + 1, by omega⟩
  left_inv p := by
    dsimp only
    split_ifs <;> exact Fin.ext (by simp only [Sum.elim_inl, Sum.elim_inr]; omega)
  right_inv s := by
    rcases s with n | n <;> dsimp only [Sum.elim_inl, Sum.elim_inr]
    · rw [if_pos (by omega)]
      exact congrArg Sum.inl (Fin.ext (by simp))
    · rw [if_neg (by omega)]
      exact congrArg Sum.inr (Fin.ext (by simp; omega))

theorem orderedLoop_eq_elim (p : Fin (2 * g)) :
    orderedLoop p = Sum.elim SurfaceLoop.b SurfaceLoop.a (placeEquiv p) := by
  simp only [orderedLoop, placeEquiv, Equiv.coe_fn_mk]
  split_ifs <;> rfl

variable (G g) in
/-- The points `x_n` and the inverses of the points `y_n`. -/
def invertedPoint : Loops g →
    Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g) :=
  Sum.elim (fun n => universalPoint (ClassicalFunctions G) g (.inl n))
    fun n => (universalPoint (ClassicalFunctions G) g (.inr n))⁻¹

variable (G g) in
/-- The inversion of the points `y_n`. -/
def invertSecond :
    FramedRing (ClassicalFunctions G) g →ₐ[ℂ] FramedRing (ClassicalFunctions G) g :=
  framedLift (invertedPoint G g)

theorem map_invertSecond (s : Loops g) :
    Points.map (invertSecond G g) (universalPoint (ClassicalFunctions G) g s) =
      invertedPoint G g s :=
  map_framedLift_universalPoint _ s

theorem invertSecond_invertSecond :
    (invertSecond G g).comp (invertSecond G g) = AlgHom.id ℂ _ := by
  refine PiTensorProduct.algHom_ext fun s => ?_
  have h : Points.map (invertSecond G g)
      (Points.map (invertSecond G g) (universalPoint (ClassicalFunctions G) g s)) =
        universalPoint (ClassicalFunctions G) g s := by
    rw [map_invertSecond]
    rcases s with n | n
    · exact map_invertSecond (.inl n)
    · simp only [invertedPoint, Sum.elim_inr, map_inv, map_invertSecond, inv_inv]
  exact congrArg Points.hom h

variable {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- After the inversion the coefficients of the points go to entries of the ordered loops. -/
theorem map_invertSecond_coeff (hq : G.IsFrobeniusOrder q) (hFr : IsFrobeniusMap D g Fr)
    (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] (v : V.V) (φ : Module.Dual ℂ V.V) (s : Loops g) :
    Fr (invertSecond G g (PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ : Loops g => ClassicalFunctions G) s (ClassicalFunctions.coeff V v φ))) =
      entriesOf (loopMatrix D g (Sum.elim SurfaceLoop.b SurfaceLoop.a s) (pullFree hq V))
        (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) := by
  have e : invertSecond G g (PiTensorProduct.singleAlgHom (R := ℂ)
      (A := fun _ : Loops g => ClassicalFunctions G) s (ClassicalFunctions.coeff V v φ)) =
        entriesOf (pointMatrix V (invertedPoint G g s)) (φ ∘ₗ LinearMap.applyₗ (R := ℂ) v) := by
    rw [pointMatrix, entriesOf_map, entriesOf_coeffMatrix_applyₗ, ← map_invertSecond]
    rfl
  rw [e, ← entriesOf_map]
  refine congrArg (fun m => entriesOf m _) ?_
  rcases s with n | n
  · exact IsFrobeniusMap.map_pointMatrix_universalPoint hq V hFr (.inl n)
  · exact IsFrobeniusMap.map_pointMatrix_universalPoint_inv hq V hFr (.inr n)

/-- **The quantum Frobenius map of a surface with boundary is injective.** -/
theorem injective_of_isFrobeniusMap (hFr : IsFrobeniusMap D g Fr) : Function.Injective Fr := by
  classical
  obtain ⟨hq, -⟩ := id hFr
  suffices h : ∀ t, Fr (invertSecond G g t) = 0 → t = 0 by
    refine (injective_iff_map_eq_zero Fr).2 fun x hx => ?_
    have hinv : invertSecond G g (invertSecond G g x) = x :=
      DFunLike.congr_fun invertSecond_invertSecond x
    rw [← hinv, h (invertSecond G g x) (by rw [hinv, hx]), map_zero]
  intro t ht
  by_contra hne
  obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
  choose V hV v φ hb using hb
  let B := Basis.piTensorProduct fun _ : Loops g => b
  have hsupp : (B.repr t).support.Nonempty :=
    Finsupp.support_nonempty_iff.2 fun h => hne (B.repr.map_eq_zero_iff.1 h)
  obtain ⟨J, hJ⟩ := hsupp
  let S : Finset κ := (B.repr t).support.biUnion fun K => Finset.univ.image K
  let M : Submodule ℂ (ClassicalFunctions G) := Submodule.span ℂ (b '' S)
  have : Module.Finite ℂ M := FiniteDimensional.span_of_finite ℂ (S.finite_toSet.image b)
  choose a ha using fun s : Loops g => exists_valueAt_eq M (b.coord (J s) ∘ₗ M.subtype)
  choose z hz hz' using fun p : Fin (2 * g) => exists_natural_pullFree hq (a (placeEquiv p))
  obtain ⟨χ, hχ⟩ := exists_functional_moduliAlgebra D z hz
  let L : FramedRing (ClassicalFunctions G) g →ₗ[ℂ] ℂ :=
    χ ∘ₗ Fr.toLinearMap ∘ₗ (invertSecond G g).toLinearMap
  have key : ∀ K : Loops g → κ, L (B K) = ∏ s, valueAt (a s) (b (K s)) := fun K => by
    have hB : B K = (List.ofFn fun p => PiTensorProduct.singleAlgHom (R := ℂ)
        (A := fun _ : Loops g => ClassicalFunctions G) (placeEquiv p)
          (b (K (placeEquiv p)))).prod := by
      rw [List.prod_ofFn, Equiv.prod_comp placeEquiv fun s => PiTensorProduct.singleAlgHom
        (R := ℂ) (A := fun _ : Loops g => ClassicalFunctions G) s (b (K s))]
      rw [Basis.piTensorProduct_apply]
      change PiTensorProduct.tprodMonoidHom ℂ (fun s => b (K s)) =
        ∏ s, PiTensorProduct.tprodMonoidHom ℂ (MonoidHom.mulSingle _ s (b (K s)))
      rw [← map_prod]
      exact congrArg _ (Finset.univ_prod_mulSingle _).symm
    have hf : L (B K) = χ (List.ofFn fun p => entriesOf
        (loopMatrix D g (orderedLoop p) (haveI := hV (K (placeEquiv p));
          pullFree hq (V (K (placeEquiv p)))))
        (φ (K (placeEquiv p)) ∘ₗ LinearMap.applyₗ (R := ℂ) (v (K (placeEquiv p))))).prod := by
      refine congrArg χ ?_
      change Fr (invertSecond G g (B K)) = _
      rw [hB, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun p => ?_))
      have := hV (K (placeEquiv p))
      rw [Function.comp_apply, Function.comp_apply, hb, map_invertSecond_coeff hq hFr,
        orderedLoop_eq_elim]
    refine hf.trans ((hχ _ _).trans ?_)
    rw [← Equiv.prod_comp placeEquiv fun s => valueAt (a s) (b (K s))]
    refine Finset.prod_congr rfl fun p _ => ?_
    have := hV (K (placeEquiv p))
    rw [hb (K (placeEquiv p)), valueAt_coeff]
    exact congrArg (fun e : Module.End ℂ (V (K (placeEquiv p))).V =>
      φ (K (placeEquiv p)) (e (v (K (placeEquiv p))))) (hz' p (V (K (placeEquiv p))))
  have h0 : L t = 0 := by
    change χ (Fr (invertSecond G g t)) = 0
    rw [ht, map_zero]
  refine Finsupp.mem_support_iff.1 hJ (Eq.trans ?_ h0)
  conv_rhs => rw [← B.linearCombination_repr t]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, Finset.sum_eq_single_of_mem J hJ]
  · rw [map_smul, key, Finset.prod_eq_one fun s _ => ?_, smul_eq_mul, mul_one]
    refine (ha s ⟨b (J s), Submodule.subset_span ⟨J s, ?_, rfl⟩⟩).trans ?_
    · exact Finset.mem_biUnion.2 ⟨J, hJ, Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩⟩
    · simp
  · intro K hK hKJ
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hKJ
    rw [map_smul, key, Finset.prod_eq_zero (Finset.mem_univ s), smul_zero]
    refine (ha s ⟨b (K s), Submodule.subset_span ⟨K s, ?_, rfl⟩⟩).trans ?_
    · exact Finset.mem_biUnion.2 ⟨K, hK, Finset.mem_image.2 ⟨s, Finset.mem_univ _, rfl⟩⟩
    · simp [hs]

end ShortProofs.CharacterVariety.Model

end
