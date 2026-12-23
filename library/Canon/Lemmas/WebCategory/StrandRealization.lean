/-
Monoidal functors from planar webs to representations, given by strand models.
-/
import Canon.Hopf.FDRep.Tensor
import Canon.Lemmas.Bicategory.PresentedStrandModel
import Canon.Skein.Spider.TensorWord
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# Realizing strand models by representations

A strand model of planar webs puts one label on every strand.  When the combinations of labels
allowed on each colour form a representation of a bialgebra and the operator of every piece
commutes with the action, the model is a linear monoidal functor from the category of webs to
finite-dimensional representations.

* `Skein.StrandRealization`: representations of the colours with their coordinates.
* `Skein.StrandRealization.wordCoord`: the coordinates of a tensor product along a word.
* `Skein.StrandRealization.Realizes`: a morphism is the operator of a combination of webs.
* `Skein.StrandRealization.functor`: the functor, with its monoidal and linear structures.
-/

universe u v w

open CategoryTheory MonoidalCategory PresentedBicategory TensorProduct

namespace Skein

open PlanarWebSignature

/-- The tensor product along two words is the tensor product along their concatenation. -/
def tensorWordAppend {C : Type u} [Category.{v} C] [MonoidalCategory C] {α : Type w} (f : α → C) :
    ∀ x y : List α, tensorWord f x ⊗ tensorWord f y ≅ tensorWord f (x ++ y)
  | [], y => λ_ (tensorWord f y)
  | c :: x, y => α_ (f c) (tensorWord f x) (tensorWord f y) ≪≫
      whiskerLeftIso (f c) (tensorWordAppend f x y)

variable {K : Type u} [Field K] {A : Type v} [Ring A] [Bialgebra K A] {S : PlanarWebSignature}
  {Λ : Type w}

/-- Representations of the colours with coordinates on the labels allowed on the colours. -/
structure StrandRealization (M : StrandModel K (Piece.dom (S := S)) (Piece.cod (S := S)) Λ)
    (A : Type v) [Ring A] [Bialgebra K A] where
  /-- The representation of a colour. -/
  obj : S.Colour → Hopf.FDRep K A
  /-- Its coordinates. -/
  coord : ∀ c, (obj c).V →ₗ[K] (Λ →₀ K)
  /-- The coordinates determine a vector. -/
  coord_injective : ∀ c, Function.Injective (coord c)
  /-- The coordinates are the combinations of the allowed labels. -/
  range_coord : ∀ c, LinearMap.range (coord c) = Finsupp.supported K K {a | M.ok c a}

namespace StrandRealization

section Lists

variable (K Λ)

/-- Writing a label in front of lists of labels. -/
noncomputable def consLists : (Λ →₀ K) ⊗[K] (List Λ →₀ K) →ₗ[K] (List Λ →₀ K) :=
  Finsupp.lmapDomain K K (fun p => p.1 :: p.2) ∘ₗ
    (finsuppTensorFinsupp' K Λ (List Λ)).toLinearMap

/-- Concatenating lists of labels. -/
noncomputable def catLists : (List Λ →₀ K) ⊗[K] (List Λ →₀ K) →ₗ[K] (List Λ →₀ K) :=
  Finsupp.lmapDomain K K (fun p => p.1 ++ p.2) ∘ₗ
    (finsuppTensorFinsupp' K (List Λ) (List Λ)).toLinearMap

variable {K Λ}

/-- A label in front of a list. -/
@[simp] theorem consLists_single (a : Λ) (s : List Λ) (b c : K) :
    consLists K Λ (Finsupp.single a b ⊗ₜ[K] Finsupp.single s c) =
      Finsupp.single (a :: s) (b * c) := by
  rw [consLists, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Two lists side by side. -/
@[simp] theorem catLists_single (s t : List Λ) (b c : K) :
    catLists K Λ (Finsupp.single s b ⊗ₜ[K] Finsupp.single t c) =
      Finsupp.single (s ++ t) (b * c) := by
  rw [catLists, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The empty list is neutral on the left. -/
theorem catLists_nil_left (b : K) (w : List Λ →₀ K) :
    catLists K Λ (Finsupp.single [] b ⊗ₜ[K] w) = b • w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [tmul_add, map_add, hf, hg, smul_add]
  | single s c => simp

/-- Concatenation after writing a label in front. -/
theorem catLists_consLists (a : Λ →₀ K) (s t : List Λ →₀ K) :
    catLists K Λ (consLists K Λ (a ⊗ₜ[K] s) ⊗ₜ[K] t) =
      consLists K Λ (a ⊗ₜ[K] catLists K Λ (s ⊗ₜ[K] t)) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_tmul, map_add, hf, hg]
  | single a b =>
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [add_tmul, tmul_add, map_add, hf, hg]
    | single s c =>
      induction t using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [tmul_add, map_add, hf, hg]
      | single t d => simp [mul_assoc]

/-- Concatenation is associative. -/
theorem catLists_assoc (s t r : List Λ →₀ K) :
    catLists K Λ (catLists K Λ (s ⊗ₜ[K] t) ⊗ₜ[K] r) =
      catLists K Λ (s ⊗ₜ[K] catLists K Λ (t ⊗ₜ[K] r)) := by
  induction s using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [add_tmul, map_add, hf, hg]
  | single s b =>
    induction t using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [add_tmul, tmul_add, map_add, hf, hg]
    | single t c =>
      induction r using Finsupp.induction_linear with
      | zero => simp
      | add f g hf hg => simp only [tmul_add, map_add, hf, hg]
      | single r d => simp [mul_assoc]

/-- The empty list is neutral on the right. -/
theorem catLists_nil_right (b : K) (w : List Λ →₀ K) :
    catLists K Λ (w ⊗ₜ[K] Finsupp.single [] b) = b • w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_tmul, map_add, hf, hg, smul_add]
  | single s c => simp [mul_comm]

/-- Writing labels around lists is concatenation. -/
theorem catLists_single_eq_embed (pre post : List Λ) (w : List Λ →₀ K) :
    catLists K Λ (catLists K Λ (Finsupp.single pre 1 ⊗ₜ[K] w) ⊗ₜ[K] Finsupp.single post 1) =
      embed K pre post w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp only [tmul_add, add_tmul, map_add, hf, hg]
  | single s c => simp

end Lists

variable {M : StrandModel K (Piece.dom (S := S)) (Piece.cod (S := S)) Λ}
  (R : StrandRealization M A)

/-- The coordinates of the tensor product along a word. -/
noncomputable def wordCoord : ∀ x : List S.Colour,
    (tensorWord R.obj x).V →ₗ[K] (List Λ →₀ K)
  | [] => Finsupp.lsingle []
  | c :: x => consLists K Λ ∘ₗ TensorProduct.map (R.coord c) (wordCoord x)

/-- The coordinates of a product of a vector of the first colour and one of the other colours. -/
theorem wordCoord_cons (c : S.Colour) (x : List S.Colour) (a : (R.obj c).V)
    (b : (tensorWord R.obj x).V) :
    R.wordCoord (c :: x) (a ⊗ₜ[K] b) = consLists K Λ (R.coord c a ⊗ₜ[K] R.wordCoord x b) :=
  rfl

/-- The coordinates determine a vector. -/
theorem wordCoord_injective : ∀ x, Function.Injective (R.wordCoord x)
  | [] => Finsupp.single_injective []
  | c :: x => by
    obtain ⟨f, hf⟩ := LinearMap.exists_leftInverse_of_injective (R.coord c)
      (LinearMap.ker_eq_bot.2 (R.coord_injective c))
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (R.wordCoord x)
      (LinearMap.ker_eq_bot.2 (wordCoord_injective x))
    intro a b h
    have hmap : Function.Injective (TensorProduct.map (R.coord c) (R.wordCoord x)) :=
      Function.LeftInverse.injective (g := TensorProduct.map f g) fun a => by
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hf, hg, TensorProduct.map_id,
          LinearMap.id_apply]
    refine hmap ?_
    have hcons : Function.Injective (consLists K Λ) :=
      (Finsupp.mapDomain_injective fun p q e =>
        Prod.ext (List.cons.inj e).1 (List.cons.inj e).2).comp
        (finsuppTensorFinsupp' K Λ (List Λ)).injective
    exact hcons h

/-- The coordinates are the combinations of the states of the word. -/
theorem range_wordCoord :
    ∀ x, LinearMap.range (R.wordCoord x) = Finsupp.supported K K (M.states x)
  | [] => by
    change LinearMap.range (Finsupp.lsingle ([] : List Λ) : K →ₗ[K] List Λ →₀ K) = _
    rw [show M.states ([] : List S.Colour) = {([] : List Λ)} from
        Set.ext fun s => List.forall₂_nil_left_iff, Finsupp.supported_eq_span_single,
      Set.image_singleton]
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨r, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨r, by simp⟩
    · rintro _ rfl
      exact ⟨1, rfl⟩
  | c :: x => by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      change consLists K Λ (TensorProduct.map (R.coord c) (R.wordCoord x) z) ∈ _
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add f g hf hg => rw [map_add, map_add]; exact add_mem hf hg
      | tmul a b =>
        rw [TensorProduct.map_tmul]
        have ha : R.coord c a ∈ Finsupp.supported K K {a | M.ok c a} :=
          R.range_coord c ▸ ⟨a, rfl⟩
        have hb : R.wordCoord x b ∈ Finsupp.supported K K (M.states x) :=
          range_wordCoord x ▸ ⟨b, rfl⟩
        rw [Finsupp.supported_eq_span_single] at ha
        generalize R.coord c a = u at ha ⊢
        induction ha using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨l, hl, rfl⟩ := h
          refine map_mem_of_forall_single
            (consLists K Λ ∘ₗ TensorProduct.mk K _ _ (Finsupp.single l (1 : K))) (fun s hs => ?_) hb
          simp only [LinearMap.comp_apply, TensorProduct.mk_apply, consLists_single, mul_one]
          exact Finsupp.single_mem_supported K 1 (List.Forall₂.cons hl hs)
        | zero => simp
        | add f g _ _ hf hg => rw [add_tmul, map_add]; exact add_mem hf hg
        | smul r f _ hf => rw [← smul_tmul', map_smul]; exact Submodule.smul_mem _ r hf
    · rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨s, hs, rfl⟩
      obtain ⟨l, t, hl, ht, rfl⟩ := List.forall₂_cons_left_iff.1 hs
      obtain ⟨a, ha⟩ : Finsupp.single l (1 : K) ∈ LinearMap.range (R.coord c) :=
        R.range_coord c ▸ Finsupp.single_mem_supported K 1 hl
      obtain ⟨b, hb⟩ : Finsupp.single t (1 : K) ∈ LinearMap.range (R.wordCoord x) :=
        range_wordCoord x ▸ Finsupp.single_mem_supported K 1 ht
      refine ⟨a ⊗ₜ[K] b, (R.wordCoord_cons c x a b).trans ?_⟩
      rw [ha, hb, consLists_single, mul_one]

/-- The coordinates of a vector are combinations of states. -/
theorem wordCoord_mem (x : List S.Colour) (a : (tensorWord R.obj x).V) :
    R.wordCoord x a ∈ Finsupp.supported K K (M.states x) :=
  R.range_wordCoord x ▸ LinearMap.mem_range_self _ a

/-- The coordinates of a product along two words. -/
theorem wordCoord_append : ∀ (x y : List S.Colour) (a : (tensorWord R.obj x).V)
    (b : (tensorWord R.obj y).V),
    R.wordCoord (x ++ y) ((tensorWordAppend R.obj x y).hom.1 (a ⊗ₜ[K] b)) =
      catLists K Λ (R.wordCoord x a ⊗ₜ[K] R.wordCoord y b)
  | [], y, (a : K), b => by
    change R.wordCoord y (a • b) = catLists K Λ (Finsupp.single [] a ⊗ₜ[K] _)
    rw [map_smul, catLists_nil_left]
  | c :: x, y, a, b => by
    suffices h : R.wordCoord (c :: (x ++ y)) ∘ₗ (tensorWordAppend R.obj (c :: x) y).hom.1 =
        catLists K Λ ∘ₗ TensorProduct.map (R.wordCoord (c :: x)) (R.wordCoord y) from
      LinearMap.congr_fun h (a ⊗ₜ[K] b)
    refine TensorProduct.ext_threefold fun h t b => ?_
    change consLists K Λ (R.coord c h ⊗ₜ[K] R.wordCoord (x ++ y)
        ((tensorWordAppend R.obj x y).hom.1 (t ⊗ₜ[K] b))) =
      catLists K Λ (consLists K Λ (R.coord c h ⊗ₜ[K] R.wordCoord x t) ⊗ₜ[K] R.wordCoord y b)
    rw [catLists_consLists, wordCoord_append x y t b]

/-- The morphism `φ` is the operator of the combination of webs `m` in coordinates. -/
def Realizes {x y : List S.Colour} (m : S.Diagram K)
    (φ : tensorWord R.obj x ⟶ tensorWord R.obj y) : Prop :=
  ∀ a, R.wordCoord y (φ.1 a) = stateOp M.loc m (R.wordCoord x a)

variable {R}

/-- A realizing morphism is unique. -/
theorem Realizes.unique {x y : List S.Colour} {m : S.Diagram K}
    {φ ψ : tensorWord R.obj x ⟶ tensorWord R.obj y} (h : R.Realizes m φ) (h' : R.Realizes m ψ) :
    φ = ψ :=
  Hopf.FDRep.hom_ext (LinearMap.ext fun a => R.wordCoord_injective y ((h a).trans (h' a).symm))

/-- The identity realizes the empty web. -/
theorem realizes_id (x : List S.Colour) : R.Realizes 1 (𝟙 (tensorWord R.obj x)) := fun a => by
  rw [stateOp_one]
  rfl

/-- Composites realize products, the lower factor first. -/
theorem Realizes.comp {x y z : List S.Colour} {m m' : S.Diagram K}
    {φ : tensorWord R.obj x ⟶ tensorWord R.obj y} {ψ : tensorWord R.obj y ⟶ tensorWord R.obj z}
    (h : R.Realizes m φ) (h' : R.Realizes m' ψ) : R.Realizes (m * m') (φ ≫ ψ) := fun a => by
  rw [stateOp_mul, LinearMap.comp_apply, ← h a, ← h']
  rfl

/-- Sums realize sums. -/
theorem Realizes.add {x y : List S.Colour} {m m' : S.Diagram K}
    {φ ψ : tensorWord R.obj x ⟶ tensorWord R.obj y}
    (h : R.Realizes m φ) (h' : R.Realizes m' ψ) : R.Realizes (m + m') (φ + ψ) := fun a => by
  rw [map_add, LinearMap.add_apply, ← h a, ← h' a, Hopf.FDRep.add_val, LinearMap.add_apply,
    map_add]

/-- Multiples realize multiples. -/
theorem Realizes.smul {x y : List S.Colour} {m : S.Diagram K}
    {φ : tensorWord R.obj x ⟶ tensorWord R.obj y} (h : R.Realizes m φ) (r : K) :
    R.Realizes (r • m) (r • φ) := fun a => by
  rw [map_smul, LinearMap.smul_apply, ← h a, Hopf.FDRep.smul_val, LinearMap.smul_apply, map_smul]

/-- Strands on the left. -/
theorem Realizes.whiskerLeft {x y : List S.Colour} {m : S.Diagram K}
    {φ : tensorWord R.obj x ⟶ tensorWord R.obj y} (h : R.Realizes m φ) (l : List S.Colour) :
    R.Realizes (whisk K l [] m) ((tensorWordAppend R.obj l x).inv ≫ tensorWord R.obj l ◁ φ ≫
      (tensorWordAppend R.obj l y).hom) := by
  intro z
  obtain ⟨z, rfl⟩ : ∃ w, (tensorWordAppend R.obj l x).hom.1 w = z :=
    ⟨(tensorWordAppend R.obj l x).inv.1 z,
      LinearMap.congr_fun (congrArg Subtype.val (tensorWordAppend R.obj l x).inv_hom_id) z⟩
  rw [Hopf.FDRep.comp_val, LinearMap.comp_apply, ← LinearMap.comp_apply _ _ z,
    ← Hopf.FDRep.comp_val, Iso.hom_inv_id, Hopf.FDRep.id_val, LinearMap.id_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | tmul a b =>
    erw [R.wordCoord_append, R.wordCoord_append]
    have hb := h b
    change catLists K Λ (R.wordCoord l a ⊗ₜ[K] R.wordCoord y (φ.1 b)) = _
    rw [hb]
    have hw := R.wordCoord_mem x b
    generalize R.wordCoord x b = w at hw ⊢
    refine (map_eq_of_forall_single
      (stateOp M.loc (whisk K l [] m) ∘ₗ (catLists K Λ ∘ₗ (TensorProduct.mk K _ _).flip w))
      (catLists K Λ ∘ₗ (TensorProduct.mk K _ _).flip (stateOp M.loc m w)) (fun s hs => ?_)
      (R.wordCoord_mem l a)).symm
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
    have e : ∀ u : List Λ →₀ K,
        catLists K Λ (Finsupp.single s 1 ⊗ₜ[K] u) = embed K s [] u := fun u => by
      rw [← catLists_single_eq_embed, catLists_nil_right, one_smul]
    rw [e, e]
    exact LinearMap.congr_fun (stateOp_whisk_comp_embed M.loc l [] (M.length_eq hs) rfl m) w

/-- Strands on the right. -/
theorem Realizes.whiskerRight {x y : List S.Colour} {m : S.Diagram K}
    {φ : tensorWord R.obj x ⟶ tensorWord R.obj y} (h : R.Realizes m φ) (r : List S.Colour) :
    R.Realizes (whisk K [] r m) ((tensorWordAppend R.obj x r).inv ≫ φ ▷ tensorWord R.obj r ≫
      (tensorWordAppend R.obj y r).hom) := by
  intro z
  obtain ⟨z, rfl⟩ : ∃ w, (tensorWordAppend R.obj x r).hom.1 w = z :=
    ⟨(tensorWordAppend R.obj x r).inv.1 z,
      LinearMap.congr_fun (congrArg Subtype.val (tensorWordAppend R.obj x r).inv_hom_id) z⟩
  rw [Hopf.FDRep.comp_val, LinearMap.comp_apply, ← LinearMap.comp_apply _ _ z,
    ← Hopf.FDRep.comp_val, Iso.hom_inv_id, Hopf.FDRep.id_val, LinearMap.id_apply]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | tmul a b =>
    erw [R.wordCoord_append, R.wordCoord_append]
    have ha := h a
    change catLists K Λ (R.wordCoord y (φ.1 a) ⊗ₜ[K] R.wordCoord r b) = _
    rw [ha]
    have hw := R.wordCoord_mem x a
    generalize R.wordCoord x a = w at hw ⊢
    refine (map_eq_of_forall_single
      (stateOp M.loc (whisk K [] r m) ∘ₗ (catLists K Λ ∘ₗ TensorProduct.mk K _ _ w))
      (catLists K Λ ∘ₗ TensorProduct.mk K _ _ (stateOp M.loc m w)) (fun s hs => ?_)
      (R.wordCoord_mem r b)).symm
    simp only [LinearMap.comp_apply, TensorProduct.mk_apply]
    have e : ∀ u : List Λ →₀ K,
        catLists K Λ (u ⊗ₜ[K] Finsupp.single s 1) = embed K [] s u := fun u => by
      rw [← catLists_single_eq_embed, catLists_nil_left, one_smul]
    rw [e, e]
    exact LinearMap.congr_fun (stateOp_whisk_comp_embed M.loc [] r rfl (M.length_eq hs) m) w

/-- A combination of webs between two words is realized by some morphism. -/
def IsRealizable (R : StrandRealization M A) (x y : List S.Colour) (m : S.Diagram K) : Prop :=
  ∃ φ : tensorWord R.obj x ⟶ tensorWord R.obj y, R.Realizes m φ

/-- A morphism realizes `m` as soon as it has the right values on the states. -/
theorem realizes_of_states {x y : List S.Colour} {m : S.Diagram K}
    {φ : tensorWord R.obj x ⟶ tensorWord R.obj y}
    (h : ∀ s ∈ M.states x, ∃ a, R.wordCoord x a = Finsupp.single s 1 ∧
      R.wordCoord y (φ.1 a) = stateOp M.loc m (Finsupp.single s 1)) : R.Realizes m φ := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _
    (LinearMap.ker_eq_bot.2 (R.wordCoord_injective x))
  intro a
  have e := map_eq_of_forall_single (R.wordCoord y ∘ₗ φ.1 ∘ₗ g) (stateOp M.loc m) (fun s hs => ?_)
    (R.wordCoord_mem x a)
  · rwa [LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply g, hg,
      LinearMap.id_apply] at e
  · obtain ⟨b, hb, hφ⟩ := h s hs
    rw [← hφ, ← hb, LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply g, hg,
      LinearMap.id_apply]

/-- Combinations with the same operator on states are realized together. -/
theorem IsRealizable.congr {x y : List S.Colour} {m m' : S.Diagram K}
    (hm : R.IsRealizable x y m)
    (h : ∀ s ∈ M.states x,
      stateOp M.loc m (Finsupp.single s 1) = stateOp M.loc m' (Finsupp.single s 1)) :
    R.IsRealizable x y m' := by
  obtain ⟨φ, hφ⟩ := hm
  exact ⟨φ, fun a => (hφ a).trans (map_eq_of_forall_single _ _ h (R.wordCoord_mem x a))⟩

/-- Products of realized combinations are realized. -/
theorem IsRealizable.comp {x y z : List S.Colour} {m m' : S.Diagram K}
    (h : R.IsRealizable x y m) (h' : R.IsRealizable y z m') : R.IsRealizable x z (m * m') :=
  ⟨_, h.choose_spec.comp h'.choose_spec⟩

/-- Realized combinations between strands are realized. -/
theorem IsRealizable.whisk {x y : List S.Colour} {m : S.Diagram K} (h : R.IsRealizable x y m)
    (l r : List S.Colour) :
    R.IsRealizable (l ++ x ++ r) (l ++ y ++ r) (PresentedBicategory.whisk K l r m) := by
  have e := (h.choose_spec.whiskerLeft l).whiskerRight r
  rw [whisk_whisk] at e
  simp only [List.nil_append] at e
  exact ⟨_, e⟩

/-- A web made of realized pieces is realized. -/
theorem isRealizable_layerProd {x y : List S.Colour} {d : List S.Layer} (hd : S.IsWeb x y d)
    (hp : ∀ l ∈ d, R.IsRealizable l.2.1.dom l.2.1.cod (layer K [] l.2.1 [])) :
    R.IsRealizable x y (layerProd K d) := by
  induction d generalizing x with
  | nil =>
    rw [IsWeb, isDiag_nil_iff] at hd
    subst hd
    exact ⟨𝟙 _, realizes_id x⟩
  | cons l d ih =>
    obtain ⟨-, -, rfl, h4⟩ := isDiag_cons_iff.1 hd
    have h := (hp l (List.mem_cons_self ..)).whisk l.1 l.2.2
    rw [layer, whisk_ι] at h
    simp only [List.append_nil, List.nil_append] at h
    exact h.comp (ih h4 fun l' hl' => hp l' (List.mem_cons_of_mem _ hl'))

variable (hpiece : ∀ p : S.Piece, ∃ φ : tensorWord R.obj p.dom ⟶ tensorWord R.obj p.cod,
  R.Realizes (layer K [] p []) φ)
include hpiece

/-- Every combination of webs is realized. -/
theorem exists_realizes {x y : List S.Colour} {m : S.Diagram K} (hm : m ∈ webSpan K x y) :
    ∃ φ : tensorWord R.obj x ⟶ tensorWord R.obj y, R.Realizes m φ := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact isRealizable_layerProd hd fun l _ => hpiece l.2.1
  | zero => exact ⟨0, fun a => by simp⟩
  | add m m' _ _ h h' =>
    obtain ⟨φ, hφ⟩ := h
    obtain ⟨ψ, hψ⟩ := h'
    exact ⟨_, hφ.add hψ⟩
  | smul r m _ h =>
    obtain ⟨φ, hφ⟩ := h
    exact ⟨_, hφ.smul r⟩

variable {rel : S.Relations K}
  (hrel : ∀ {x y : List S.Colour} {m : S.Diagram K},
    m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations rel) () x y →
    ∀ w ∈ Finsupp.supported K K (M.states x), stateOp M.loc m w = 0)
include hrel

/-- Every morphism of webs has a realization by all its representatives. -/
theorem exists_realizes_hom {X Y : PlanarWebCategory S rel} (f : X ⟶ Y) :
    ∃ φ : tensorWord R.obj X.word ⟶ tensorWord R.obj Y.word,
      ∀ m (hm : m ∈ webSpan K X.word Y.word),
        PlanarWebCategory.homMk (s := X) (t := Y) m hm = f → R.Realizes m φ := by
  obtain ⟨m₀, hm₀, rfl⟩ := Hom₂.exists_mk f
  obtain ⟨φ, hφ⟩ := exists_realizes hpiece hm₀
  refine ⟨φ, fun m hm e a => ?_⟩
  have h := hrel (Hom₂.mk_eq_mk_iff.1 e) _ (R.wordCoord_mem _ a)
  erw [map_sub, LinearMap.sub_apply, sub_eq_zero] at h
  exact (hφ a).trans h.symm

/-- The functor of a realized strand model. -/
noncomputable def functor : PlanarWebCategory S rel ⥤ Hopf.FDRep K A where
  obj X := tensorWord R.obj X.word
  map f := (exists_realizes_hom hpiece hrel f).choose
  map_id X := ((exists_realizes_hom hpiece hrel (𝟙 X)).choose_spec 1
    (one_mem_cells_of_eq () rfl) rfl).unique (realizes_id X.word)
  map_comp {X Y Z} f g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk g
    exact ((exists_realizes_hom hpiece hrel _).choose_spec (m * m') (mul_mem_cells hm hm')
      rfl).unique (((exists_realizes_hom hpiece hrel _).choose_spec m hm rfl).comp
        ((exists_realizes_hom hpiece hrel _).choose_spec m' hm' rfl))

/-- The functor takes a combination of webs to the morphism with its operator. -/
theorem realizes_map {X Y : PlanarWebCategory S rel} {m : S.Diagram K}
    (hm : m ∈ webSpan K X.word Y.word) :
    R.Realizes m ((functor hpiece hrel).map (PlanarWebCategory.homMk (s := X) (t := Y) m hm)) :=
  (exists_realizes_hom hpiece hrel _).choose_spec m hm rfl

/-- The functor takes the morphism of an equality of words to the empty web. -/
theorem realizes_map_eqToHom {X Y : PlanarWebCategory S rel} (h : X = Y) :
    R.Realizes 1 ((functor hpiece hrel).map (eqToHom h)) := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  exact realizes_id X.word

/-- The functor respects sums. -/
theorem functor_additive : (functor hpiece hrel).Additive where
  map_add {X Y f g} := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨m', hm', rfl⟩ := Hom₂.exists_mk g
    exact ((exists_realizes_hom hpiece hrel _).choose_spec (m + m') (add_mem hm hm') rfl).unique
      ((realizes_map hpiece hrel hm).add (realizes_map hpiece hrel hm'))

/-- The functor is linear. -/
theorem functor_linear : (functor hpiece hrel).Linear K where
  map_smul {X Y} f r := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    exact ((exists_realizes_hom hpiece hrel _).choose_spec (r • m) (Submodule.smul_mem _ r hm)
      rfl).unique ((realizes_map hpiece hrel hm).smul r)

/-- The monoidal structure of the functor: concatenation of words. -/
noncomputable def functorCoreMonoidal : (functor hpiece hrel).CoreMonoidal where
  εIso := Iso.refl _
  μIso X Y := tensorWordAppend R.obj X.word Y.word
  μIso_hom_natural_left {X Y} f Z := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    have h := ((exists_realizes_hom hpiece hrel _).choose_spec _
      (whisk_right_mem_cells Z.word rfl hm) rfl).unique
        ((realizes_map hpiece hrel hm).whiskerRight Z.word)
    exact ((Iso.eq_inv_comp _).1 h).symm
  μIso_hom_natural_right {Y Y'} X f := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    have h := ((exists_realizes_hom hpiece hrel _).choose_spec _
      (whisk_left_mem_cells X.word hm) rfl).unique
        ((realizes_map hpiece hrel hm).whiskerLeft X.word)
    exact ((Iso.eq_inv_comp _).1 h).symm
  associativity X Y Z := by
    refine Hopf.FDRep.hom_ext (TensorProduct.ext_threefold fun a b c =>
      R.wordCoord_injective _ ?_)
    refine (realizes_map_eqToHom hpiece hrel
      (congrArg PlanarWebCategory.mk (List.append_assoc X.word Y.word Z.word)) _).trans ?_
    rw [stateOp_one, LinearMap.id_apply]
    refine (R.wordCoord_append _ _ _ _).trans ?_
    refine Eq.trans ?_ (R.wordCoord_append _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (fun w => catLists K Λ (_ ⊗ₜ[K] w))
      (R.wordCoord_append _ _ _ _).symm)
    refine (congrArg (fun w => catLists K Λ (w ⊗ₜ[K] _)) (R.wordCoord_append _ _ _ _)).trans ?_
    exact catLists_assoc ..
  left_unitality X := by
    refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun (a : K) b =>
      R.wordCoord_injective _ (Eq.symm ?_))
    refine (realizes_map_eqToHom hpiece hrel
      (congrArg PlanarWebCategory.mk (List.nil_append X.word)) _).trans ?_
    rw [stateOp_one, LinearMap.id_apply]
    refine (R.wordCoord_append [] X.word a b).trans ((catLists_nil_left a _).trans ?_)
    exact ((R.wordCoord X.word).map_smul a b).symm
  right_unitality X := by
    refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun b (a : K) =>
      R.wordCoord_injective _ (Eq.symm ?_))
    refine (realizes_map_eqToHom hpiece hrel
      (congrArg PlanarWebCategory.mk (List.append_nil X.word)) _).trans ?_
    rw [stateOp_one, LinearMap.id_apply]
    refine (R.wordCoord_append X.word [] b a).trans ((catLists_nil_right a _).trans ?_)
    exact ((R.wordCoord X.word).map_smul a b).symm

/-- The functor is monoidal. -/
@[reducible]
noncomputable def functorMonoidal : (functor hpiece hrel).Monoidal :=
  (functorCoreMonoidal hpiece hrel).toMonoidal

end StrandRealization

end Skein
