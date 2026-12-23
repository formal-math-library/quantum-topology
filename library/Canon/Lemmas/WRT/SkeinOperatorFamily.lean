/-
The operators of the skeins of a surface with several components on the tensor product of the
spaces of the components.
-/
import Canon.Lemmas.Skein.ClopenParts
import Canon.Lemmas.WRT.SkeinOperator
import Canon.Lemmas.LinearAlgebra.PiTensorEnd
import Mathlib.LinearAlgebra.PiTensorProduct.Basic

/-!
# The operators of the skeins of a surface with several components

Let the open sets `U i` partition a surface `F`, with a Heegaard splitting of the 3-sphere along
each of them.  The skein algebra of `F` acts on the tensor product of the spaces of the
splittings: the class of a framed link acts by the tensor product of the operators of its parts.

## Main results

* `WRT.HeegaardSplitting.exists_algHom_skeinOperator_family`: this action is a homomorphism of
  algebras, over every ring of coefficients and at every unit.
* `WRT.HeegaardSplitting.surjective_of_surjective_parts`: it is surjective when the spaces are
  finite free and the action of each piece is surjective.
-/

open scoped Manifold ContDiff TensorProduct
open Skein

noncomputable section

namespace WRT.HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀} [J.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  [T2Space F] {oF : Manifold.Orientation J F} {ι : Type*} {U : ι → TopologicalSpace.Opens F}
  {oU : ∀ i, Manifold.Orientation J (U i)} {g : ι → ℕ}

/-- **The operators of the skeins of a surface with several components form a representation.**
For every partition of a surface `F` into open sets with a Heegaard splitting of the 3-sphere
along each, over every ring and at every unit, some homomorphism of algebras from the skein
algebra of `F` to the endomorphisms of the tensor product of the spaces sends the class of a
framed link to the tensor product of the operators of its parts. -/
theorem exists_algHom_skeinOperator_family (hU : ∀ p : F, ∃! i, p ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val) (s : ∀ i, HeegaardSplitting (oU i) (g i))
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ ρ : SkeinModule (thickenedOrientation oF) R A →ₐ[R]
        Module.End R (⨂[R] i, BHMVSpace (s i) R A),
      ∀ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        ρ (SkeinModule.mk (thickenedOrientation oF) R A L) =
          PiTensorProduct.map fun i => skeinOperator (s i) R A
            (SkeinModule.mk (thickenedOrientation (oU i)) R A (L.clopenPart hU i)) := by
  classical
  choose op hop using fun i => (s i).exists_algHom_skeinOperator R A
  simp only [← hop]
  let f : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) → Module.End R (⨂[R] i, BHMVSpace (s i) R A) :=
    fun L => PiTensorProduct.map fun i =>
      op i (SkeinModule.mk (thickenedOrientation (oU i)) R A (L.clopenPart hU i))
  -- changing the part over one piece changes one factor
  have hupd : ∀ (L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (i : ι),
      (∀ k ≠ i, L'.clopenPart hU k = L.clopenPart hU k) →
      f L' = PiTensorProduct.map (Function.update
        (fun k => op k (SkeinModule.mk (thickenedOrientation (oU k)) R A (L.clopenPart hU k))) i
        (op i (SkeinModule.mk (thickenedOrientation (oU i)) R A (L'.clopenPart hU i)))) := by
    intro L L' i h
    refine congrArg PiTensorProduct.map (funext fun k => ?_)
    rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self]
    · rw [Function.update_of_ne hk, h k hk]
  have hlift : ∃ Φ : SkeinModule (thickenedOrientation oF) R A →ₗ[R]
      Module.End R (⨂[R] i, BHMVSpace (s i) R A),
      ∀ L, Φ (SkeinModule.mk (thickenedOrientation oF) R A L) = f L :=
    ⟨SkeinModule.lift (thickenedOrientation oF) R A f
      (fun L L' h => congrArg PiTensorProduct.map <| funext fun i => by
        rw [SkeinModule.mk_eq_of_isotopic _ R A (h.clopenPart hU i)])
      (fun Lp L0 Li h => by
        obtain ⟨i, hi, hne⟩ := h.clopenPart_cases hU hoU
        rw [hupd Lp Lp i fun k _ => rfl, hupd Lp L0 i fun k hk => (hne k hk).1,
          hupd Lp Li i fun k hk => (hne k hk).2, SkeinModule.mk_skeinTriple _ R A hi, map_add,
          map_smul, map_smul, PiTensorProduct.map_update_add, PiTensorProduct.map_update_smul,
          PiTensorProduct.map_update_smul])
      (fun L L' h => by
        obtain ⟨i, hi, hne⟩ := h.clopenPart_cases hU hoU
        rw [hupd L L i fun k _ => rfl, hupd L L' i fun k hk => hne k hk,
          SkeinModule.mk_trivialUnion _ R A hi, ← neg_smul, ← neg_smul, map_smul,
          PiTensorProduct.map_update_smul]),
      fun L => SkeinModule.lift_mk _ _ _ _ _ _ _ L⟩
  obtain ⟨Φ, hΦ⟩ := hlift
  have hone : Φ 1 = 1 := by
    rw [SkeinAlgebra.one_def, hΦ]
    simp only [f, FramedLink.clopenPart_empty, ← SkeinAlgebra.one_def, map_one]
    exact PiTensorProduct.map_one
  have hmul : ∀ x y, Φ (x * y) = Φ x * Φ y := by
    have h₁ : ∀ (Lx : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (y : SkeinModule (thickenedOrientation oF) R A),
        Φ (SkeinModule.mk (thickenedOrientation oF) R A Lx * y) =
          Φ (SkeinModule.mk (thickenedOrientation oF) R A Lx) * Φ y := by
      intro Lx y
      refine LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
        (g := Φ.comp (LinearMap.mulLeft R (SkeinModule.mk (thickenedOrientation oF) R A Lx)))
        (g' := (LinearMap.mulLeft R (Φ (SkeinModule.mk (thickenedOrientation oF) R A Lx))).comp Φ)
        fun Ly => ?_) y
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, SkeinAlgebra.mk_mul_mk, hΦ, f,
        FramedLink.clopenPart_stack, ← PiTensorProduct.map_mul]
      exact congrArg PiTensorProduct.map <| funext fun i => by
        rw [← map_mul, SkeinAlgebra.mk_mul_mk]
    intro x y
    refine LinearMap.congr_fun (SkeinModule.hom_ext (thickenedOrientation oF) R A
      (g := Φ.comp (LinearMap.mulRight R y))
      (g' := (LinearMap.mulRight R (Φ y)).comp Φ) fun Lx => ?_) x
    exact h₁ Lx y
  exact ⟨AlgHom.ofLinearMap Φ hone hmul, fun L => hΦ L⟩

/-- A homomorphism which sends every framed link to the tensor product of the operators of its
parts is surjective when the spaces are finite free and the operators of each piece are all
endomorphisms: the link of one piece, seen in the whole surface, gives the maps acting on one
factor, and these generate. -/
theorem surjective_of_surjective_parts [Finite ι] (hU : ∀ p : F, ∃! i, p ∈ U i)
    (hoU : ∀ i, (oU i).Preserves oF Subtype.val) (s : ∀ i, HeegaardSplitting (oU i) (g i))
    {R : Type*} [CommRing R] {A : Rˣ} [∀ i, Module.Free R (BHMVSpace (s i) R A)]
    [∀ i, Module.Finite R (BHMVSpace (s i) R A)]
    {ρ : SkeinModule (thickenedOrientation oF) R A →ₐ[R]
        Module.End R (⨂[R] i, BHMVSpace (s i) R A)}
    (hρ : ∀ L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      ρ (SkeinModule.mk (thickenedOrientation oF) R A L) =
        PiTensorProduct.map fun i => skeinOperator (s i) R A
          (SkeinModule.mk (thickenedOrientation (oU i)) R A (L.clopenPart hU i)))
    (hs : ∀ i, Function.Surjective (skeinOperator (s i) R A)) : Function.Surjective ρ := by
  classical
  have := Fintype.ofFinite ι
  choose op hop using fun i => (s i).exists_algHom_skeinOperator R A
  simp only [← hop] at hρ
  -- maps acting on one factor
  have hone : ∀ (i : ι) (x : SkeinModule (thickenedOrientation (oU i)) R A),
      PiTensorProduct.map (Function.update
        (fun k => (1 : Module.End R (BHMVSpace (s k) R A))) i (op i x)) ∈ ρ.range := by
    intro i x
    have hj := contMDiff_pieceInclusion (J := J) (U := U) i
    have hinj : Function.Injective (pieceInclusion U i) := fun a b h =>
      Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg Prod.snd h :)
    have ho := preserves_pieceInclusion (hoU i)
    let B : Module.End R (BHMVSpace (s i) R A) →ₗ[R] Module.End R (⨂[R] k, BHMVSpace (s k) R A) :=
      (PiTensorProduct.piTensorHomMap (R := R) (s := fun k => BHMVSpace (s k) R A)
        (t := fun k => BHMVSpace (s k) R A)).comp
        ((PiTensorProduct.tprod R).toLinearMap
          (fun k => (1 : Module.End R (BHMVSpace (s k) R A))) i)
    have hB : ∀ f, B f = PiTensorProduct.map (Function.update
        (fun k => (1 : Module.End R (BHMVSpace (s k) R A))) i f) :=
      fun f => PiTensorProduct.piTensorHomMap_tprod_eq_map _
    have hx : B.comp (op i).toLinearMap =
        ρ.toLinearMap.comp (SkeinModule.map (thickenedOrientation (oU i)) (thickenedOrientation oF)
          R A (pieceInclusion U i)) := SkeinModule.hom_ext _ R A fun L => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, SkeinModule.map_mk hj hinj ho, hρ,
        hB]
      refine congrArg PiTensorProduct.map (funext fun k => ?_)
      rcases eq_or_ne k i with rfl | hk
      · rw [Function.update_self]
        refine congrArg _ (congrArg _ (SetLike.coe_injective ?_))
        rw [FramedLink.coe_clopenPart, FramedLink.coe_map hj hinj ho, Set.preimage_image_eq _ hinj]
      · rw [Function.update_of_ne hk]
        have he : (L.map (pieceInclusion U i) :
            FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)).clopenPart hU k = ∅ := SetLike.coe_injective (by
          rw [FramedLink.coe_clopenPart, FramedLink.coe_map hj hinj ho, FramedLink.coe_empty]
          exact Set.preimage_eq_empty
            (by simpa using disjoint_image_range_pieceInclusion hU hk id (L : Set (U i × ℝ))))
        rw [he, ← SkeinAlgebra.one_def, map_one]
    exact ⟨_, (LinearMap.congr_fun hx x).symm.trans (hB _)⟩
  -- products of them
  have hall : ∀ x : ∀ i, SkeinModule (thickenedOrientation (oU i)) R A,
      PiTensorProduct.map (fun i => op i (x i)) ∈ ρ.range := by
    intro x
    have key : ∀ t : Finset ι, PiTensorProduct.map
        (fun i => if i ∈ t then op i (x i) else 1) ∈ ρ.range := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty, if_false]
        rw [PiTensorProduct.map_one]
        exact one_mem _
      | insert j t hj ih =>
        have e : (fun i => if i ∈ insert j t then op i (x i) else 1) = fun i =>
            Function.update (fun k => (1 : Module.End R (BHMVSpace (s k) R A))) j (op j (x j)) i *
              (if i ∈ t then op i (x i) else 1) := by
          funext i
          rcases eq_or_ne i j with rfl | hi
          · simp [hj]
          · simp [hi]
        rw [e, PiTensorProduct.map_mul]
        exact mul_mem (hone j (x j)) ih
    simpa using key Finset.univ
  intro T
  have hT : T ∈ Submodule.span R (Set.range fun x : ∀ i, SkeinModule (thickenedOrientation (oU i))
      R A => PiTensorProduct.map fun i => op i (x i)) := by
    rw [PiTensorProduct.span_range_map_eq_top (g := fun i => op i)
      fun i => by rw [funext (hop i), (hs i).range_eq, Submodule.span_univ]]
    exact Submodule.mem_top
  exact (Submodule.span_le (p := Subalgebra.toSubmodule ρ.range)).2
    (Set.range_subset_iff.2 hall) hT

end WRT.HeegaardSplitting
