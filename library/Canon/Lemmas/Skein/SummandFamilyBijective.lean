/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SummandFamily
import Canon.Lemmas.Skein.StatedDisjointSum
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.QuantumTrace.Unique.ArcSpanFaces
import Mathlib.RingTheory.PiTensorProduct

/-!
# The stated skein algebra of a finite disjoint union of copies of a surface

Let the surface `S` be the disjoint union of finitely many summands `j f : S₀ → S`
(`Skein.IsSummand`), copies of one surface `S₀`.  A homomorphism of algebras from the stated
skein algebra of `S` to the tensor power, indexed by `f`, of the stated skein algebra of `S₀`
which sends the class of every stated tangle to the tensor product of the classes of its parts
over the summands is bijective.  The case of two summands, as a linear equivalence, is
`Skein.StatedSkein.exists_linearEquiv_sum`.

A stated tangle of `S` is the union of its part over one summand and of its part over the
others, and the stack of the first above the second is isotopic to this union.  So the class of a
stated tangle is the ordered product of the classes of its parts, pushed forward to `S`; this
gives a left inverse.  The images of the push-forwards are the elementary tensors with one
factor different from `1`, and these generate the tensor power as an algebra.

## Main statements

* `Skein.StatedTangle.exists_stack_isotopic_of_isSummand`: a stated tangle is isotopic to the
  stack of its part over a summand above its part over the complement of the summand.
* `Skein.StatedSkein.mk_eq_prod_ofFn_mapEmbedding`: the class of a stated tangle is the ordered
  product of the classes of its parts.
* `Skein.StatedSkein.bijective_of_tprod_boundaryPart`: the bijectivity.
-/

open scoped Manifold ContDiff TensorProduct
open Set Function

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace H S₀] [IsManifold I ∞ S₀]
  {F : Type*}

/-! ### The parts of a stated tangle over summands -/

section Tangles

variable {o : Manifold.Orientation I S} {o₀ : Manifold.Orientation I S₀} {L : Type*}

/-- The part over a summand of the image of a stated tangle of the summand is the tangle. -/
theorem StatedTangle.boundaryPart_mapEmbedding_self {j : S₀ → S} {ret : S → S₀}
    (h : IsSummand o₀ o j ret) (T : StatedTangle I (I.boundary S₀) L) :
    (T.mapEmbedding h.isMarkedEmbedding_boundary).boundaryPart h = T :=
  Subtype.ext (Prod.ext (preimage_image_eq _ h.injective_prodMap)
    (funext fun _ => preimage_image_eq _ h.injective_prodMap))

/-- A set over the range of a map has no point over the range of a map whose range is disjoint
from the first. -/
theorem preimage_prodMap_image_of_disjoint {α β γ : Type*} {f : α → γ} {f' : β → γ}
    (hd : Disjoint (range f') (range f)) (A : Set (α × ℝ)) :
    Prod.map f' (id : ℝ → ℝ) ⁻¹' (Prod.map f (id : ℝ → ℝ) '' A) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro p ⟨q, -, hq⟩
  exact disjoint_left.1 hd ⟨p.1, rfl⟩ ⟨q.1, congrArg Prod.fst hq⟩

/-- The part over a summand of the image of a stated tangle of another summand, disjoint from
the first, is empty. -/
theorem StatedTangle.boundaryPart_mapEmbedding_of_disjoint {j j' : S₀ → S} {ret ret' : S → S₀}
    (h : IsSummand o₀ o j ret) (h' : IsSummand o₀ o j' ret')
    (hd : Disjoint (range j') (range j)) (T : StatedTangle I (I.boundary S₀) L) :
    (T.mapEmbedding h.isMarkedEmbedding_boundary).boundaryPart h' =
      StatedTangle.empty I (I.boundary S₀) L :=
  Subtype.ext (Prod.ext (preimage_prodMap_image_of_disjoint hd _)
    (funext fun _ => preimage_prodMap_image_of_disjoint hd _))

/-- **A stated tangle is the stack of its part over a summand above the rest.**  For a summand
`j : S₀ → S` of the surface `S` and a stated tangle `T` of `S` there is a stated tangle `U` of
`S`, the part of `T` over the complement of the summand, such that the stack of the image of the
part of `T` over the summand above `U` is isotopic to `T`.  The part of `U` over the summand is
empty, and over a summand disjoint from `j` the tangles `U` and `T` have the same part. -/
theorem StatedTangle.exists_stack_isotopic_of_isSummand {j : S₀ → S} {ret : S → S₀}
    (h : IsSummand o₀ o j ret) (T : StatedTangle I (I.boundary S) L) :
    ∃ U : StatedTangle I (I.boundary S) L,
      (((T.boundaryPart h).mapEmbedding h.isMarkedEmbedding_boundary).stack U).IsotopicB T ∧
      U.boundaryPart h = StatedTangle.empty I (I.boundary S₀) L ∧
      ∀ {j' : S₀ → S} {ret' : S → S₀} (h' : IsSummand o₀ o j' ret'),
        Disjoint (range j') (range j) → U.boundaryPart h' = T.boundaryPart h' := by
  obtain ⟨U, hU1, hU2⟩ := T.exists_restrict_of_isClopen h.isClopen_range.compl
  have hrange : range (Prod.map j (id : ℝ → ℝ)) = Prod.fst ⁻¹' range j := by
    rw [range_prodMap, range_id, prod_univ]
  have himage : ∀ A : Set (S × ℝ), Prod.map j (id : ℝ → ℝ) '' (Prod.map j (id : ℝ → ℝ) ⁻¹' A) ∪
      A ∩ Prod.fst ⁻¹' (range j)ᶜ = A := fun A => by
    rw [image_preimage_eq_inter_range, hrange, preimage_compl, inter_union_compl]
  have hempty : ∀ A : Set (S × ℝ),
      Prod.map j (id : ℝ → ℝ) ⁻¹' (A ∩ Prod.fst ⁻¹' (range j)ᶜ) = ∅ := fun A =>
    eq_empty_of_forall_notMem fun p hp => hp.2 ⟨p.1, rfl⟩
  refine ⟨U, StatedTangle.stack_isotopic_union_of_isClopen h.isClopen_range ?_ ?_ ?_,
    Subtype.ext (Prod.ext ?_ (funext fun l => ?_)), fun {j' ret'} h' hd =>
    Subtype.ext (Prod.ext ?_ (funext fun l => ?_))⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨q.1, rfl⟩
  · intro p hp
    rw [hU1] at hp
    exact hp.2
  · refine Prod.ext ?_ (funext fun l => ?_)
    · change T.1.1 = Prod.map j (id : ℝ → ℝ) '' (Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1) ∪ U.1.1
      rw [hU1, himage]
    · change T.1.2 l = Prod.map j (id : ℝ → ℝ) '' (Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.2 l) ∪ U.1.2 l
      rw [hU2, himage]
  · change Prod.map j (id : ℝ → ℝ) ⁻¹' U.1.1 = ∅
    rw [hU1, hempty]
  · change Prod.map j (id : ℝ → ℝ) ⁻¹' U.1.2 l = ∅
    rw [hU2, hempty]
  · change Prod.map j' (id : ℝ → ℝ) ⁻¹' U.1.1 = Prod.map j' (id : ℝ → ℝ) ⁻¹' T.1.1
    rw [hU1, preimage_inter]
    exact inter_eq_left.2 fun p _ => disjoint_left.1 hd ⟨p.1, rfl⟩
  · change Prod.map j' (id : ℝ → ℝ) ⁻¹' U.1.2 l = Prod.map j' (id : ℝ → ℝ) ⁻¹' T.1.2 l
    rw [hU2, preimage_inter]
    exact inter_eq_left.2 fun p _ => disjoint_left.1 hd ⟨p.1, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A stated tangle of a surface covered by summands whose parts over all the summands are empty
is the empty tangle. -/
theorem StatedTangle.eq_empty_of_forall_boundaryPart {j : F → S₀ → S} {ret : F → S → S₀}
    (h : ∀ f, IsSummand o₀ o (j f) (ret f)) (hcover : ∀ x, ∃ f, x ∈ range (j f))
    (T : StatedTangle I (I.boundary S) L)
    (hT : ∀ f, T.boundaryPart (h f) = StatedTangle.empty I (I.boundary S₀) L) :
    T = StatedTangle.empty I (I.boundary S) L := by
  have key : ∀ (A : Set (S × ℝ)), (∀ f, Prod.map (j f) (id : ℝ → ℝ) ⁻¹' A = ∅) → A = ∅ := by
    intro A hA
    refine eq_empty_of_forall_notMem fun p hp => ?_
    obtain ⟨f, x, hx⟩ := hcover p.1
    have hmem : (x, p.2) ∈ Prod.map (j f) (id : ℝ → ℝ) ⁻¹' A := by
      change (j f x, p.2) ∈ A
      rw [hx]
      exact hp
    rw [hA f] at hmem
    exact hmem
  refine Subtype.ext (Prod.ext (key _ fun f => ?_) (funext fun l => key _ fun f => ?_))
  · exact congrArg (fun K : StatedTangle I (I.boundary S₀) L => K.1.1) (hT f)
  · exact congrArg (fun K : StatedTangle I (I.boundary S₀) L => K.1.2 l) (hT f)

end Tangles

namespace StatedSkein

variable (o : Manifold.Orientation I S) (o₀ : Manifold.Orientation I S₀) (R : Type*) [CommRing R]
  (r : Rˣ)

/-- **The class of a stated tangle is the ordered product of the classes of its parts.**  Let the
surface `S` be covered by pairwise disjoint summands `j f : S₀ → S`, and let `g` enumerate
without repetition indices such that the parts of the stated tangle `T` over all the other
summands are empty.  Then the class of `T` in the stated skein algebra of `S` is the product, in
the order of the enumeration, of the classes of the images in `S` of the parts of `T`. -/
theorem mk_eq_prod_ofFn_mapEmbedding {j : F → S₀ → S} {ret : F → S → S₀}
    (h : ∀ f, IsSummand o₀ o (j f) (ret f)) (hcover : ∀ x, ∃ f, x ∈ range (j f))
    (hdisj : ∀ f g, f ≠ g → Disjoint (range (j f)) (range (j g))) :
    ∀ (n : ℕ) (g : Fin n → F), Injective g → ∀ T : StatedSurfaceTangle I S,
      (∀ f, f ∉ range g → T.boundaryPart (h f) = StatedTangle.empty I (I.boundary S₀) ℤˣ) →
      mk o R r T = (List.ofFn fun i => mk o R r
        ((T.boundaryPart (h (g i))).mapEmbedding (h (g i)).isMarkedEmbedding_boundary)).prod := by
  intro n
  induction n with
  | zero =>
    intro g _ T hT
    rw [List.ofFn_zero, List.prod_nil, one_def,
      StatedTangle.eq_empty_of_forall_boundaryPart h hcover T fun f =>
        hT f (by rintro ⟨i, -⟩; exact i.elim0)]
  | succ n ih =>
    intro g hg T hT
    obtain ⟨U, hiso, hUa, hUf⟩ := T.exists_stack_isotopic_of_isSummand (h (g 0))
    have hne : ∀ i : Fin n, g i.succ ≠ g 0 := fun i hi => Fin.succ_ne_zero i (hg hi)
    have hU : ∀ f, f ∉ range (g ∘ Fin.succ) →
        U.boundaryPart (h f) = StatedTangle.empty I (I.boundary S₀) ℤˣ := by
      intro f hf
      by_cases hf0 : f = g 0
      · rw [hf0]
        exact hUa
      · rw [hUf (h f) (hdisj f (g 0) hf0)]
        refine hT f ?_
        rintro ⟨i, rfl⟩
        induction i using Fin.cases with
        | zero => exact hf0 rfl
        | succ i => exact hf ⟨i, rfl⟩
    have hparts : (fun i : Fin n => mk o R r (((U.boundaryPart (h ((g ∘ Fin.succ) i))).mapEmbedding
        (h ((g ∘ Fin.succ) i)).isMarkedEmbedding_boundary))) = fun i : Fin n => mk o R r
        ((T.boundaryPart (h (g i.succ))).mapEmbedding (h (g i.succ)).isMarkedEmbedding_boundary) :=
      funext fun i => by
        change mk o R r ((U.boundaryPart (h (g i.succ))).mapEmbedding _) = _
        rw [hUf (h (g i.succ)) (hdisj _ _ (hne i))]
    rw [List.ofFn_succ, List.prod_cons, ← hparts, ← ih (g ∘ Fin.succ)
      (hg.comp (Fin.succ_injective n)) U hU, mk_mul_mk]
    exact (mk_eq_of_isotopic hiso).symm

/-- **The stated skein algebra of a finite disjoint union of copies of a surface is the tensor
power.**  Let the surface `S` be the disjoint union of finitely many summands `j f : S₀ → S`.
Then a homomorphism of algebras from the stated skein algebra of `S` to the tensor power,
indexed by `f`, of the stated skein algebra of `S₀` which sends the class of every stated tangle
to the tensor product of the classes of its parts over the summands is bijective. -/
theorem bijective_of_tprod_boundaryPart [Finite F] {j : F → S₀ → S} {ret : F → S → S₀}
    (h : ∀ f, IsSummand o₀ o (j f) (ret f)) (hcover : ∀ x, ∃ f, x ∈ range (j f))
    (hdisj : ∀ f g, f ≠ g → Disjoint (range (j f)) (range (j g)))
    (ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o₀ R r)
    (hρ : ∀ T : StatedSurfaceTangle I S, ρ (mk o R r T) =
      PiTensorProduct.tprod R fun f => mk o₀ R r (T.boundaryPart (h f))) :
    Function.Bijective ρ := by
  classical
  have hι : ∀ f, ∃ ι : StatedSkein o₀ R r →ₗ[R] StatedSkein o R r,
      ∀ T : StatedSurfaceTangle I S₀, ι (mk o₀ R r T) =
        mk o R r (T.mapEmbedding (h f).isMarkedEmbedding_boundary) := fun f =>
    exists_linearMap_mapEmbedding R r (h f).isMarkedEmbedding_boundary
  choose ι hι using hι
  refine ⟨?_, ?_⟩
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F
    let G' : MultilinearMap R (fun _ : F => StatedSkein o₀ R r) (StatedSkein o R r) :=
      ((MultilinearMap.mkPiAlgebraFin R n (StatedSkein o R r)).domDomCongr e.symm).compLinearMap ι
    have hG' : ∀ x : F → StatedSkein o₀ R r,
        G' x = (List.ofFn fun i : Fin n => ι (e.symm i) (x (e.symm i))).prod := fun x => rfl
    have hid : (PiTensorProduct.lift G') ∘ₗ ρ.toLinearMap = LinearMap.id := by
      refine linearMap_ext o R r fun T => ?_
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, hρ, PiTensorProduct.lift.tprod, hG',
        LinearMap.id_apply, mk_eq_prod_ofFn_mapEmbedding o o₀ R r h hcover hdisj n e.symm
          e.symm.injective T fun f hf => absurd (e.symm.surjective f) hf]
      exact congrArg List.prod (congrArg List.ofFn (funext fun i => hι _ _))
    exact Function.LeftInverse.injective (g := PiTensorProduct.lift G') fun x =>
      LinearMap.congr_fun hid x
  · cases nonempty_fintype F
    have hρι : ∀ f (x : StatedSkein o₀ R r), ρ (ι f x) =
        PiTensorProduct.tprod R (update (1 : F → StatedSkein o₀ R r) f x) := by
      intro f
      have key : ρ.toLinearMap ∘ₗ ι f =
          (PiTensorProduct.tprod R).toLinearMap (1 : F → StatedSkein o₀ R r) f := by
        refine linearMap_ext o₀ R r fun T => ?_
        rw [LinearMap.comp_apply, hι, AlgHom.toLinearMap_apply, hρ,
          MultilinearMap.toLinearMap_apply]
        congr 1
        funext g
        by_cases hg : g = f
        · subst hg
          rw [update_self, StatedTangle.boundaryPart_mapEmbedding_self]
        · rw [update_of_ne hg, StatedTangle.boundaryPart_mapEmbedding_of_disjoint (h f) (h g)
            (hdisj g f hg), Pi.one_apply, one_def]
      exact fun x => LinearMap.congr_fun key x
    have hmem : ∀ (s : Finset F) (x : F → StatedSkein o₀ R r),
        PiTensorProduct.tprod R (fun f => if f ∈ s then x f else 1) ∈ ρ.range := by
      intro s x
      induction s using Finset.induction_on with
      | empty =>
        have e : (fun f : F => if f ∈ (∅ : Finset F) then x f else (1 : StatedSkein o₀ R r)) = 1 :=
          funext fun f => by simp
        rw [e]
        exact one_mem _
      | insert a s ha ih =>
        have e : (fun f => if f ∈ insert a s then x f else (1 : StatedSkein o₀ R r)) =
            update (1 : F → StatedSkein o₀ R r) a (x a) * fun f => if f ∈ s then x f else 1 := by
          funext f
          by_cases hf : f = a
          · subst hf
            simp [ha]
          · simp [hf]
        rw [e, ← PiTensorProduct.tprod_mul_tprod]
        exact mul_mem ⟨ι a (x a), hρι a (x a)⟩ ih
    have htop : (⊤ : Submodule R (⨂[R] _ : F, StatedSkein o₀ R r)) ≤
        Subalgebra.toSubmodule ρ.range := by
      rw [← PiTensorProduct.span_tprod_eq_top, Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have hx := hmem Finset.univ x
      simpa using hx
    intro y
    exact htop Submodule.mem_top

end StatedSkein

end Skein
