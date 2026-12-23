import Canon.Lemmas.ClassicalLanglands.DiscSubtuple
import Canon.Lemmas.ClassicalLanglands.DiscInclusion.Basic
import Mathlib.AlgebraicGeometry.Limits

/-!
# The disc around disjoint groups of points is the disjoint union of their discs

Let the ideal of the graphs of a tuple be the product of those of finitely many subtuples, any two
of which generate the unit ideal.  Then the functions on the disc around the tuple are the product
of those on the discs around the subtuples, so these discs are open pieces of it which cover it
and do not meet.

## Main results

* `SatakeTheory.Factorisation.bijective_discSplit`: the functions on the disc split.
* `SatakeTheory.Factorisation.isOpenImmersion_discPiece`, `exists_mem_discPiece`,
  `eq_of_discPiece_eq`: the pieces are open, cover and do not meet.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands Opposite
open Scheme (IdealSheafData)

namespace SatakeTheory.Factorisation

section Algebra

variable {A : Type*} [CommRing A] {α : Type*} [Fintype α] {C : α → Type*} [∀ a, CommRing (C a)]

/-- Surjections whose kernels generate the unit ideal in pairs and multiply to zero split a
ring. -/
theorem bijective_pi_of_ker (f : ∀ a, A →+* C a) (hf : ∀ a, Function.Surjective (f a))
    (hco : Pairwise fun a b => RingHom.ker (f a) ⊔ RingHom.ker (f b) = ⊤)
    (hprod : ∏ a, RingHom.ker (f a) = ⊥) :
    Function.Bijective (RingHom.pi f) := by
  have hco' : Pairwise fun a b => IsCoprime (RingHom.ker (f a)) (RingHom.ker (f b)) :=
    fun a b h => Ideal.isCoprime_iff_sup_eq.2 (hco h)
  constructor
  · rw [RingHom.injective_iff_ker_eq_bot, ← hprod,
      Ideal.prod_eq_iInf_of_pairwise_isCoprime fun a _ b _ h => hco' h]
    ext x
    simp [funext_iff, RingHom.mem_ker]
  · intro c
    choose x hx using fun a => hf a (c a)
    obtain ⟨y, hy⟩ := Ideal.exists_forall_sub_mem_ideal hco' x
    refine ⟨y, funext fun a => ?_⟩
    rw [← hx a]
    exact (RingHom.sub_mem_ker_iff (f a)).1 (hy a)

end Algebra

section Subschemes

variable {P : Scheme.{u}} {α : Type} [Fintype α] {I : α → P.IdealSheafData}
  {J : P.IdealSheafData} [IsAffine J.subscheme] (hle : ∀ a, J ≤ I a)

omit [Fintype α] in
/-- Restriction to a smaller closed subscheme of an affine one is surjective, and its kernel is
the inverse image of the ideal. -/
theorem surjective_and_ker_inclusion (a : α) :
    Function.Surjective (IdealSheafData.inclusion (hle a)).appTop.hom ∧
      RingHom.ker (IdealSheafData.inclusion (hle a)).appTop.hom =
        ((I a).comap J.subschemeι).ideal ⟨⊤, isAffineOpen_top J.subscheme⟩ := by
  have : IsClosedImmersion (IdealSheafData.inclusion (hle a) ≫ J.subschemeι) := by
    rw [IdealSheafData.inclusion_subschemeι]
    infer_instance
  have := IsClosedImmersion.of_comp (IdealSheafData.inclusion (hle a)) J.subschemeι
  refine ⟨Scheme.Hom.app_surjective _ ⊤ (isAffineOpen_top J.subscheme), ?_⟩
  rw [← IdealSheafData.ker_inclusion (hle a), Scheme.ker_of_isAffine]
  exact (IdealSheafData.equivOfIsAffine.apply_symm_apply _).symm

/-- A product of ideal sheaves generating the unit ideal in pairs cuts out the disjoint union of
their closed subschemes. -/
theorem bijective_inclusionSplit (hJ : J = ∏ a, I a)
    (hco : Pairwise fun a b => I a ⊔ I b = ⊤) :
    Function.Bijective (RingHom.pi fun a => (IdealSheafData.inclusion (hle a)).appTop.hom) := by
  classical
  let U : J.subscheme.affineOpens := ⟨⊤, isAffineOpen_top J.subscheme⟩
  refine bijective_pi_of_ker _ (fun a => (surjective_and_ker_inclusion hle a).1)
    (fun a b hab => ?_) ?_
  · change RingHom.ker _ ⊔ RingHom.ker _ = ⊤
    rw [(surjective_and_ker_inclusion hle a).2, (surjective_and_ker_inclusion hle b).2,
      ← Pi.sup_apply, ← IdealSheafData.ideal_sup, ← IdealSheafData.comap_sup, hco hab,
      IdealSheafData.comap_top, IdealSheafData.ideal_top, Pi.top_apply]
  · simp only [fun a => (surjective_and_ker_inclusion hle a).2]
    have key : ∀ s : Finset α, ∏ a ∈ s, ((I a).comap J.subschemeι).ideal U =
        ((∏ a ∈ s, I a).comap J.subschemeι).ideal U := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, IdealSheafData.comap_mul,
          IdealSheafData.ideal_mul, Pi.mul_apply, ih]
    have h1 : J.comap J.subschemeι = ⊥ := by
      refine (IdealSheafData.ker_inclusion le_rfl).symm.trans ?_
      rw [IdealSheafData.inclusion_id]
      exact Scheme.Hom.ker_eq_bot_of_isIso _
    rw [key, ← hJ, h1]
    rfl

end Subschemes

variable {B : Scheme.{u}} {X S : Over B} {ι : Type v} [Fintype ι]
  {α : Type} [Fintype α] {κ : α → Type w} [∀ a, Fintype (κ a)] {x : ι → (S ⟶ X)}
  {y : ∀ a, κ a → (S ⟶ X)}

/-- The change of test scheme of the identity is the identity. -/
theorem testMap_id : testMap (X := X) (𝟙 S) = 𝟙 _ := by
  apply pullback.hom_ext <;> simp [testMap]

variable [IsProper X.hom]

/-- The ideal of the graphs of a tuple lies in that of a subtuple over the same scheme. -/
theorem graphsIdeal_le {κ' : Type w} [Fintype κ'] {z : κ' → (S ⟶ X)}
    (h : IsSubtuple (𝟙 S) x z) : graphsIdeal x ≤ graphsIdeal z := by
  have := h.comap_graphsIdeal_le
  rwa [testMap_id, IdealSheafData.comap_id] at this

/-- The neighbourhoods of a subtuple are closed in those of the tuple. -/
theorem neighbourhoodMap_app_eq {κ' : Type w} [Fintype κ'] {z : κ' → (S ⟶ X)}
    (h : IsSubtuple (𝟙 S) x z) (n : ℕ) :
    h.neighbourhoodMap.app n = IdealSheafData.inclusion
      (pow_le_pow_left' (graphsIdeal_le h) (n + 1)) := by
  apply (cancel_mono (graphsIdeal x ^ (n + 1)).subschemeι).mp
  refine (h.neighbourhoodMap_ι n).trans (Eq.trans ?_ (IdealSheafData.inclusion_subschemeι _).symm)
  rw [testMap_id]
  exact Category.comp_id _

variable [IsAffine S.left] (h : ∀ a, IsSubtuple (𝟙 S) x (y a))
  (hprod : graphsIdeal x = ∏ a, graphsIdeal (y a))
  (hco : Pairwise fun a b => graphsIdeal (y a) ⊔ graphsIdeal (y b) = ⊤)

include hprod hco in
/-- At every level the neighbourhood of the tuple is split by those of the subtuples. -/
theorem bijective_neighbourhoodSplit (n : ℕ) :
    Function.Bijective (RingHom.pi fun a => ((h a).neighbourhoodMap.app n).appTop.hom) := by
  have : IsAffine (graphsIdeal x ^ (n + 1)).subscheme := isAffine_neighbourhood x n
  have hJ : graphsIdeal x ^ (n + 1) = ∏ a, graphsIdeal (y a) ^ (n + 1) := by
    rw [Finset.prod_pow, hprod]
  have hco' : Pairwise fun a b =>
      graphsIdeal (y a) ^ (n + 1) ⊔ graphsIdeal (y b) ^ (n + 1) = ⊤ := fun a b hab => by
    refine IdealSheafData.ext (funext fun V => ?_)
    have := congrFun (congrArg IdealSheafData.ideal (hco hab)) V
    simp only [IdealSheafData.ideal_sup, IdealSheafData.ideal_top, Pi.sup_apply, Pi.top_apply,
      IdealSheafData.ideal_pow, Pi.pow_apply] at this ⊢
    exact Ideal.pow_sup_pow_eq_top this
  have := bijective_inclusionSplit (fun a => pow_le_pow_left' (graphsIdeal_le (h a)) (n + 1))
    hJ hco'
  rw [show (RingHom.pi fun a => ((h a).neighbourhoodMap.app n).appTop.hom) =
      RingHom.pi fun a => (IdealSheafData.inclusion
        (pow_le_pow_left' (graphsIdeal_le (h a)) (n + 1))).appTop.hom from
    congrArg RingHom.pi (funext fun a => by rw [neighbourhoodMap_app_eq]; rfl)]
  exact this

omit [IsProper X.hom] [IsAffine S.left] [Fintype α] in
/-- Functions pull back the same along the two ways round a square of a map of towers. -/
theorem appTop_naturality {F G : ℕ ⥤ Scheme.{u}} (φ : F ⟶ G) {m n : ℕ} (f : m ⟶ n)
    (r : Γ(G.obj n, ⊤)) :
    (φ.app m).appTop ((G.map f).appTop r) = (F.map f).appTop ((φ.app n).appTop r) := by
  rw [← ConcreteCategory.comp_apply, ← Scheme.Hom.comp_appTop, ← φ.naturality,
    Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]

include hprod hco in
/-- **The functions on the disc around a tuple are the product of those on the discs around
disjoint subtuples.** -/
theorem bijective_discSplit :
    Function.Bijective (RingHom.pi fun a => (h a).discMap.hom) := by
  have hb := bijective_neighbourhoodSplit h hprod hco
  have hres : ∀ a n r, discRestrict (y a) n ((h a).discMap.hom r) =
      ((h a).neighbourhoodMap.app n).appTop.hom (discRestrict x n r) :=
    fun a n r => (h a).discRestrict_discMap n r
  constructor
  · intro r r' e
    refine sub_eq_zero.1 (eq_zero_of_forall_mem_discKer x _ fun n => (mem_discKer x).2 ?_)
    refine (hb n).1 (funext fun a => ?_)
    show ((h a).neighbourhoodMap.app n).appTop.hom _ = ((h a).neighbourhoodMap.app n).appTop.hom 0
    rw [← hres, map_sub, show (h a).discMap.hom r = (h a).discMap.hom r' from congrFun e a,
      sub_self, map_zero, map_zero]
  · intro c
    choose σ hσ using fun n => (hb n).2 fun a => discRestrict (y a) n (c a)
    have hσ' : ∀ n a, ((h a).neighbourhoodMap.app n).appTop.hom (σ n) =
        discRestrict (y a) n (c a) := fun n a => congrFun (hσ n) a
    have hcomp : ∀ n, ((graphsNeighbourhood x).map (homOfLE n.le_succ)).appTop (σ (n + 1)) =
        σ n := fun n => by
      refine (hb n).1 (funext fun a => ?_)
      refine Eq.trans ?_ ((map_discRestrict (y a) (homOfLE n.le_succ) (c a)).trans (hσ' n a).symm)
      rw [← hσ' (n + 1) a]
      exact appTop_naturality (h a).neighbourhoodMap (n := n + 1) (homOfLE n.le_succ) _
    obtain ⟨r, hr⟩ := exists_discRestrict_eq x σ hcomp
    refine ⟨r, funext fun a => sub_eq_zero.1 (eq_zero_of_forall_mem_discKer (y a) _ fun n =>
      (mem_discKer (y a)).2 ?_)⟩
    show discRestrict (y a) n ((h a).discMap.hom r - c a) = 0
    rw [map_sub, hres, hr, sub_eq_zero]
    exact congrFun (hσ n) a

/-- The product of the restrictions to the discs of the subtuples. -/
def discSplit : discRing x ⟶ CommRingCat.of (∀ a, discRing (y a)) :=
  CommRingCat.ofHom (RingHom.pi fun a => (h a).discMap.hom)

include hprod hco in
/-- It is an isomorphism. -/
theorem isIso_discSplit : IsIso (discSplit h) :=
  (ConcreteCategory.isIso_iff_bijective _).2 (bijective_discSplit h hprod hco)

include hprod hco in
/-- The disc around a subtuple is an open piece of the disc. -/
theorem isOpenImmersion_discPiece (a : α) :
    IsOpenImmersion (Spec.map (h a).discMap) := by
  have := isIso_discSplit h hprod hco
  rw [show (h a).discMap = discSplit h ≫
      CommRingCat.ofHom (Pi.evalRingHom (fun b => discRing (y b)) a) from rfl, Spec.map_comp]
  infer_instance

include hprod hco in
/-- The discs around the subtuples cover the disc. -/
theorem exists_mem_discPiece (p : Spec (discRing x)) :
    ∃ a q, Spec.map (h a).discMap q = p := by
  have := isIso_discSplit h hprod hco
  obtain ⟨q, rfl⟩ := (Spec.map (discSplit h)).surjective p
  obtain ⟨⟨a, z⟩, rfl⟩ :=
    (PrimeSpectrum.sigmaToPi_bijective fun a => discRing (y a)).2 q
  refine ⟨a, z, ?_⟩
  rw [show (h a).discMap = discSplit h ≫
      CommRingCat.ofHom (Pi.evalRingHom (fun b => discRing (y b)) a) from rfl, Spec.map_comp]
  rfl

include hprod hco in
/-- The discs around different subtuples do not meet. -/
theorem eq_of_discPiece_eq {a b : α} {q : Spec (discRing (y a))} {q' : Spec (discRing (y b))}
    (e : Spec.map (h a).discMap q = Spec.map (h b).discMap q') : a = b := by
  have := isIso_discSplit h hprod hco
  have e' : Spec.map (discSplit h) (PrimeSpectrum.sigmaToPi (fun c => discRing (y c)) ⟨a, q⟩) =
      Spec.map (discSplit h) (PrimeSpectrum.sigmaToPi (fun c => discRing (y c)) ⟨b, q'⟩) := e
  exact congrArg Sigma.fst (PrimeSpectrum.sigmaToPi_injective _
    ((Spec.map (discSplit h)).isOpenEmbedding.injective e'))

end SatakeTheory.Factorisation

end
