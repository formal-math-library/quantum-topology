/-
Families of complex structures modulo diffeomorphisms isotopic to the identity.
-/
import Canon.Lemmas.StableMappingClass.Classifying.FreeQuotient
import Canon.Lemmas.StatementNotions.OpenModuli.ComplexFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.IsotopyTransport

/-!
# Complex structures modulo isotopy

The families of complex structures on a surface which agree with a given one on an open set, modulo
families of diffeomorphisms isotopic to the identity relative to this set, are a simplicial set. It
is trivially fibrant if the diffeomorphisms are and if no diffeomorphism isotopic to the identity,
but the identity, is holomorphic.

## Main definitions

* `StatementNotions.OpenModuli.isotopyClass`: simplices of diffeomorphisms isotopic to the identity.
* `StatementNotions.OpenModuli.markedStructures`: complex structures modulo isotopy.

## Main results

* `StatementNotions.OpenModuli.trivialFibrations_toUnit_markedStructures`.
-/

open Set Filter Topology Function Manifold Bundle CategoryTheory CartesianMonoidalCategory
open MonoidalCategory HigherBord Opposite Simplicial
open StableMappingClass.EarleEells StableMappingClass.Classifying
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

section Families

/-- A smooth family of diffeomorphisms is a family of open embeddings. -/
theorem isEmbeddingFamily_move {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F : Move (𝓡∂ 2) V M) {σ : ExtendedSimplex n → V} (hσ : ContMDiff (𝓡 n) 𝓘(ℝ, V) ∞ σ) :
    IsEmbeddingFamily fun b x => F.toFun (σ b, x) :=
  ⟨fun b => F.injective (σ b), by
    have h : ContMDiff ((𝓡 n).prod (𝓡∂ 2)) (𝓘(ℝ, V).prod (𝓡∂ 2)) ∞
        fun q : ExtendedSimplex n × M => (σ q.1, q.2) :=
      (hσ.comp contMDiff_fst).prodMk contMDiff_snd
    let e : (ExtendedSimplex n × M) ≃ₘ^∞⟮(𝓡 n).prod (𝓡∂ 2), (𝓡 n).prod (𝓡∂ 2)⟯
        (ExtendedSimplex n × M) :=
      { toFun := fun q => (q.1, F.toFun (σ q.1, q.2))
        invFun := fun q => (q.1, F.invFun (σ q.1, q.2))
        left_inv := fun q => Prod.ext rfl (F.left_inv _ _)
        right_inv := fun q => Prod.ext rfl (F.right_inv _ _)
        contMDiff_toFun := contMDiff_fst.prodMk (F.contMDiff_toFun.comp h)
        contMDiff_invFun := contMDiff_fst.prodMk (F.contMDiff_invFun.comp h) }
    exact e.isLocalDiffeomorph⟩

/-- A simplex of diffeomorphisms isotopic to the identity is a family of open embeddings. -/
theorem isEmbeddingFamily_of_isSimplex {K : Set M} {φ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) K}
    (hφ : (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex φ) :
    IsEmbeddingFamily fun b x => (φ b : Equiv.Perm M) x := by
  obtain ⟨F, hF⟩ := hφ
  have h := isEmbeddingFamily_move F (contMDiff_simplexVal (n := n))
  simpa only [hF, simplexPoint_val] using h

end Families

section Orientation

/-- The standard area form. -/
def planeArea (v w : Plane) : ℝ := v 0 * w 1 - v 1 * w 0

theorem planeArea_smul_add_smul (v w : Plane) (s t : ℝ) :
    planeArea v (s • v + t • w) = t * planeArea v w := by
  simp [planeArea]
  ring

theorem planeArea_ne_zero {I : Plane →L[ℝ] Plane} (hI : ∀ v, I (I v) = -v) {v : Plane}
    (hv : v ≠ 0) : planeArea v (I v) ≠ 0 := fun h => hv <| by
  obtain ⟨a, b, hab⟩ := exists_eq_smul_add_smul finrank_euclideanSpace_fin hI hv !₂[-v 1, v 0]
  have h1 := planeArea_smul_add_smul v (I v) a b
  rw [← hab, h, mul_zero] at h1
  simp [planeArea] at h1
  ext i
  fin_cases i <;> simp <;> nlinarith

/-- A family of complex structures keeps its orientation. -/
theorem IsComplexFamily.oriented [IsManifold (𝓡∂ 2) ∞ M]
    {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily J) {x : M} {I : TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hI : ∀ v, I (I v) = -v) {b₀ : ExtendedSimplex n}
    (h : ∀ v, ∃ s t : ℝ, 0 < t ∧ J b₀ x v = s • v + t • I v) (b : ExtendedSimplex n)
    (v : TangentSpace (𝓡∂ 2) x) : ∃ s t : ℝ, 0 < t ∧ J b x v = s • v + t • I v := by
  rcases eq_or_ne v 0 with rfl | hv
  · exact ⟨0, 1, one_pos, by simp⟩
  have hcont : Continuous fun b => (J b x v : Plane) := by
    have h1 : Continuous fun b => J b x :=
      (FiberBundle.totalSpaceMk_isInducing (Plane →L[ℝ] Plane)
        (fun x : M => TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) x).continuous_iff.2
        (hJ.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))
    exact h1.eval_const v
  set τ : ExtendedSimplex n → ℝ := fun b => planeArea v (J b x v) / planeArea v (I v) with hτ
  have hI0 : planeArea v (I v) ≠ 0 := planeArea_ne_zero hI hv
  have key : ∀ (b : ExtendedSimplex n) (s t : ℝ), J b x v = s • v + t • I v → τ b = t :=
    fun b s t h => by
      have h1 : planeArea v (J b x v) = t * planeArea v (I v) :=
        (congrArg (planeArea v) h).trans (planeArea_smul_add_smul v (I v) s t)
      exact (congrArg (· / planeArea v (I v)) h1).trans (mul_div_cancel_right₀ _ hI0)
  have hτc : Continuous τ := by
    have h1 : ∀ i : Fin 2, Continuous fun b => (show Plane from J b x v) i := fun i =>
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp hcont
    exact ((continuous_const.mul (h1 1)).sub (continuous_const.mul (h1 0))).div_const _
  have hpos : 0 < τ b := by
    by_contra hb
    obtain ⟨s, t, ht, hst⟩ := h v
    obtain ⟨b', hb'⟩ := mem_range_of_exists_le_of_exists_ge hτc ⟨b, not_lt.1 hb⟩
      ⟨b₀, (key b₀ s t hst ▸ ht).le⟩
    exact planeArea_ne_zero (hJ.comp_self b' x) hv ((div_eq_zero_iff.1 hb').resolve_right hI0)
  obtain ⟨s, t, hst⟩ := exists_eq_smul_add_smul (E := Plane) finrank_euclideanSpace_fin hI hv
    (J b x v)
  exact ⟨s, t, key b s t hst ▸ hpos, hst⟩

end Orientation

section Pullback

variable {m : ℕ} {f : ExtendedSimplex n → M → M} {g : ExtendedSimplex m → M → M}
  {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
  {J' : ExtendedSimplex m → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- The pullback depends only on the map near a point. -/
theorem pullbackEnd_congr {b : ExtendedSimplex n} {c : ExtendedSimplex m} {x : M}
    (h : f b =ᶠ[𝓝 x] g c) (hJ : J b = J' c) : pullbackEnd f J b x = pullbackEnd g J' c x := by
  have e1 : (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) x : Plane →L[ℝ] Plane) = mfderiv (𝓡∂ 2) (𝓡∂ 2) (g c) x :=
    h.mfderiv_eq
  have e2 : (J b (f b x) : Plane →L[ℝ] Plane) = J' c (g c x) := by
    rw [hJ]
    exact congrArg (β := Plane →L[ℝ] Plane) (fun y => J' c y) h.eq_of_nhds
  exact congrArg₂ (fun A B : Plane →L[ℝ] Plane => A.inverse ∘L B ∘L A) e1 e2

theorem pullbackEnd_id (b : ExtendedSimplex n) (x : M) :
    pullbackEnd (fun _ x => x) J b x = J b x := by
  ext v
  have h : mfderiv (𝓡∂ 2) (𝓡∂ 2) (fun x : M => x) x = ContinuousLinearMap.id ℝ _ := mfderiv_id
  simp [pullbackEnd, h]

/-- The pullback along a composite. -/
theorem pullbackEnd_comp {f' : ExtendedSimplex n → M → M} (hf : IsEmbeddingFamily f)
    (hf' : IsEmbeddingFamily f') :
    pullbackEnd (fun b => f b ∘ f' b) J = pullbackEnd f' (pullbackEnd f J) := by
  funext b x
  ext v
  have hc : mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b ∘ f' b) x =
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f b) (f' b x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) (f' b) x) :=
    mfderiv_comp x (hf.mdifferentiableAt b _) (hf'.mdifferentiableAt b x)
  refine ((hf.comp hf').isInvertible_mfderiv b x).injective ?_
  rw [mfderiv_pullbackEnd (hf.comp hf'), hc]
  exact ((congrArg _ (mfderiv_pullbackEnd hf' b x v)).trans
    (mfderiv_pullbackEnd hf b (f' b x) _)).symm

variable [IsManifold (𝓡∂ 2) ∞ M] {K : Set M}
  {J₀ : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- Diffeomorphisms isotopic to the identity relative to an open set act on the complex structures
that are fixed there. -/
theorem IsRelComplexFamily.pullback (hK : IsOpen K) (h₀ : ∀ x v, J₀ x (J₀ x v) = -v)
    (hJ : IsRelComplexFamily J₀ K J) {φ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) K}
    (hφ : (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex φ) :
    IsRelComplexFamily J₀ K (pullbackEnd (fun b x => (φ b : Equiv.Perm M) x) J) where
  isComplexFamily := hJ.isComplexFamily.pullback (isEmbeddingFamily_of_isSimplex hφ)
  eq_of_mem b x hx := by
    rw [pullbackEnd_congr (g := fun (_ : ExtendedSimplex n) x => x) (J' := J) (c := b) ?_ rfl,
      pullbackEnd_id, hJ.eq_of_mem b x hx]
    filter_upwards [hK.mem_nhds hx] with y hy using isotopyGroup_apply_eq (φ b).2 hy
  oriented b x := by
    -- the orientation does not change along an isotopy
    obtain ⟨F, hF0, hF1, -⟩ := (φ b).2
    have hψ := isEmbeddingFamily_move (n := 1) F (σ := fun t => t.1 1)
      ((contDiff_apply ℝ ℝ 1).contMDiff.comp contMDiff_simplexVal)
    have hJb : IsComplexFamily (n := 1) fun _ => J b := ⟨fun _ => hJ.isComplexFamily.comp_self b,
      hJ.isComplexFamily.contMDiff.comp (contMDiff_const.prodMk contMDiff_snd)⟩
    have e₀ : pullbackEnd (fun (t : ExtendedSimplex 1) x => F.toFun (t.1 1, x)) (fun _ => J b)
        (ExtSimplex.vertex 0) x = J b x := by
      refine (pullbackEnd_congr (J := fun _ => J b) (J' := J) (g := fun _ x => x) (c := b) ?_
        rfl).trans (pullbackEnd_id b x)
      exact .of_forall fun y => by simpa [ExtSimplex.vertex] using hF0 y
    have e₁ : pullbackEnd (fun (t : ExtendedSimplex 1) x => F.toFun (t.1 1, x)) (fun _ => J b)
        (ExtSimplex.vertex 1) x = pullbackEnd (fun b x => (φ b : Equiv.Perm M) x) J b x :=
      pullbackEnd_congr (.of_forall fun y => by simpa [ExtSimplex.vertex] using hF1 y) rfl
    exact e₁ ▸ (hJb.pullback hψ).oriented (h₀ x) (b₀ := ExtSimplex.vertex 0)
      (e₀.symm ▸ hJ.oriented b x) (ExtSimplex.vertex 1)

end Pullback

section Quotient

variable {J₀ : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x} {K : Set M}
  {φ ψ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) K}
  {J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}

/-- The action of families of diffeomorphisms isotopic to the identity, from the right. -/
def pull (φ : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) K)
    (J : ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x) :
    ExtendedSimplex n → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x :=
  pullbackEnd (fun b x => (φ b : Equiv.Perm M) x) J

theorem pull_one : pull (1 : ExtendedSimplex n → isotopyGroup (𝓡∂ 2) K) J = J :=
  funext fun b => funext fun x => pullbackEnd_id b x

theorem pull_mul (hφ : (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex φ)
    (hψ : (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex ψ) : pull (φ * ψ) J = pull ψ (pull φ J) :=
  pullbackEnd_comp (isEmbeddingFamily_of_isSimplex hφ) (isEmbeddingFamily_of_isSimplex hψ)

variable (K) in
/-- The simplices of diffeomorphisms isotopic to the identity. -/
def isotopyClass : FamilyClass Unit (isotopyGroup (𝓡∂ 2) K) where
  good _ φ := (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex (φ ())
  good_map θ _ h := h.map θ

/-- Diffeomorphisms isotopic to the identity are trivially fibrant if their families extend. -/
theorem trivialFibrations_toUnit_isotopyClass (h : (smoothIsotopyGroup (𝓡∂ 2) K).HasExtensions) :
    SSet.trivialFibrations (toUnit (isotopyClass K).toSSet) :=
  (isotopyClass K).trivialFibrations_toUnit ⟨fun _ => 1, (smoothIsotopyGroup (𝓡∂ 2) K).one⟩
    fun l g hg => by
      obtain ⟨f, hf, hfg⟩ := h l (g ()) hg
      exact ⟨fun _ => f, hf, fun j _ s hs => hfg j s hs⟩

variable [IsManifold (𝓡∂ 2) ∞ M]

/-- A simplex of complex structures as a family. -/
def toFamily {d : SimplexCategoryᵒᵖ} (J : (complexClass J₀ K).toSSet.obj d) :
    ExtendedSimplex d.unop.len → ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x :=
  fun b x => J.1 x b

variable (J₀ K)

/-- Two families of complex structures are equivalent if a family of diffeomorphisms isotopic to the
identity carries one to the other. -/
def markedSetoid (d : SimplexCategoryᵒᵖ) : Setoid ((complexClass J₀ K).toSSet.obj d) where
  r J J' := ∃ φ : ExtendedSimplex d.unop.len → isotopyGroup (𝓡∂ 2) K,
    (smoothIsotopyGroup (𝓡∂ 2) K).IsSimplex φ ∧ pull φ (toFamily J) = toFamily J'
  iseqv :=
    { refl := fun J => ⟨1, (smoothIsotopyGroup (𝓡∂ 2) K).one, pull_one⟩
      symm := fun {J J'} ⟨φ, hφ, h⟩ => ⟨φ⁻¹, hφ.inv, by
        rw [← h, ← pull_mul (ψ := φ⁻¹) hφ hφ.inv, mul_inv_cancel, pull_one]⟩
      trans := fun {J J' J''} ⟨φ, hφ, h⟩ ⟨ψ, hψ, h'⟩ => ⟨φ * ψ, hφ.mul hψ, by
        rw [pull_mul hφ hψ, h, h']⟩ }

/-- The complex structures which agree with `J₀` on `K`, modulo diffeomorphisms isotopic to the
identity. -/
def markedStructures : SSet.{0} where
  obj d := Quotient (markedSetoid J₀ K d)
  map {d d'} θ := ↾(Quotient.map ((complexClass J₀ K).toSSet.map θ) fun J J' ⟨φ, hφ, h⟩ =>
    ⟨fun b => φ (ExtSimplex.map θ.unop.toOrderHom b), hφ.map _,
      funext fun b => congrFun h (ExtSimplex.map θ.unop.toOrderHom b)⟩)
  map_id d := by
    ext x
    induction x using Quotient.inductionOn with
    | h x =>
      exact congrArg (Quotient.mk _)
        (ConcreteCategory.congr_hom ((complexClass J₀ K).toSSet.map_id d) x)
  map_comp θ θ' := by
    ext x
    induction x using Quotient.inductionOn with
    | h x =>
      exact congrArg (Quotient.mk _)
        (ConcreteCategory.congr_hom ((complexClass J₀ K).toSSet.map_comp θ θ') x)

variable {J₀ K}

/-- The class of a family. -/
def toMarked : (complexClass J₀ K).toSSet ⟶ markedStructures J₀ K where
  app d := ↾(Quotient.mk (markedSetoid J₀ K d))
  naturality _ _ _ := rfl

/-- The action of the simplices of diffeomorphisms isotopic to the identity. -/
def markedAct (hK : IsOpen K) (h₀ : ∀ x v, J₀ x (J₀ x v) = -v) :
    (complexClass J₀ K).toSSet ⊗ (isotopyClass K).toSSet ⟶ (complexClass J₀ K).toSSet where
  app _ := ↾fun z => ⟨fun x b => pull (z.2.1 ()) (toFamily z.1) b x,
    IsRelComplexFamily.pullback hK h₀ z.1.2 z.2.2⟩
  naturality _ _ _ := rfl

/-- **Complex structures modulo isotopy are trivially fibrant**, if the diffeomorphisms isotopic to
the identity are and no such diffeomorphism but the identity is holomorphic. -/
theorem trivialFibrations_toUnit_markedStructures (hJ₀ : IsComplexFamily (n := 0) fun _ => J₀)
    (hK : IsOpen K) (hfree : ∀ φ ∈ isotopyGroup (𝓡∂ 2) K,
      ∀ J : ∀ x : M, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x,
      IsRelComplexFamily (n := 0) J₀ K (fun _ => J) →
      (∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v)) → φ = 1)
    (hext : SSet.trivialFibrations (toUnit (isotopyClass K).toSSet)) :
    SSet.trivialFibrations (toUnit (markedStructures J₀ K)) := by
  have h₀ : ∀ x v, J₀ x (J₀ x v) = -v := hJ₀.comp_self ⟨fun _ => 1, by simp⟩
  refine trivialFibrations_toUnit_of_trivialFibrations (p := toMarked)
    (trivialFibrations_of_torsor _ (fun d => Quotient.mk_surjective) (markedAct hK h₀)
      (fun d J φ => ?_) (fun d J J' h => ?_) hext) (trivialFibrations_toUnit_complexClass hJ₀)
  · exact (Quotient.sound (s := markedSetoid J₀ K d) ⟨φ.1 (), φ.2, rfl⟩).symm
  · obtain ⟨φ, hφ, e⟩ := Quotient.exact h
    refine ⟨⟨fun _ => φ, hφ⟩, Subtype.ext (funext fun x => funext fun b =>
      congrFun (congrFun e b) x), fun ψ hψ => Subtype.ext (funext fun _ => funext fun b => ?_)⟩
    have hψ' : pull (ψ.1 ()) (toFamily J) = toFamily J' :=
      funext fun b => funext fun x => congrFun (congrFun (congrArg Subtype.val hψ) x) b
    -- the quotient of the two families is holomorphic
    have h1 : pull (ψ.1 () * φ⁻¹) (toFamily J) = toFamily J := by
      rw [pull_mul (ψ := φ⁻¹) ψ.2 hφ.inv, hψ', ← e, ← pull_mul (ψ := φ⁻¹) hφ hφ.inv, mul_inv_cancel,
        pull_one]
    have hJ : IsRelComplexFamily J₀ K (toFamily J) := J.2
    have h2 := hfree _ (ψ.1 () b * (φ b)⁻¹).2 (toFamily J b) (hJ.member b) fun x v => by
      have h3 := mfderiv_pullbackEnd (J := toFamily J)
        (isEmbeddingFamily_of_isSimplex (SmoothGroup.IsSimplex.mul ψ.2 hφ.inv)) b x v
      rw [← h3]
      exact congrArg _ (DFunLike.congr_fun (congrFun (congrFun h1 b) x) v).symm
    exact mul_inv_eq_one.1 (Subtype.ext h2)

end Quotient

end StatementNotions.OpenModuli
