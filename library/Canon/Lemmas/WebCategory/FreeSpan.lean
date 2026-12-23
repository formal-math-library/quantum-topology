/-
The morphisms of the free category of planar webs.
-/
import Canon.Lemmas.WebCategory.Slices
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# Free webs form a free module on the isotopy classes

With no relations besides isotopy, the morphisms between two words are the formal linear
combinations of the isotopy classes of webs between them.

* `Skein.PlanarWebSignature.classMap`: the combination of classes of a combination of lists of
  layers, lists that are not webs between the two words going to zero.
* `Skein.PlanarWebCategory.freeEquiv`: the linear equivalence.
-/

universe u

open PresentedBicategory

namespace Skein

noncomputable section

namespace PlanarWebSignature

variable (K : Type u) [CommRing K] {S : PlanarWebSignature} (s t : List S.Colour)

open Classical in
/-- The class of a list of layers as a basis vector, zero if it is no web from `s` to `t`. -/
def classVec (d : List S.Layer) : S.WebClass s t →₀ K :=
  if h : S.IsWeb s t d then Finsupp.single (Quot.mk _ ⟨d, h⟩) 1 else 0

/-- The linear map that sends a list of layers to its class. -/
def classMap : S.Diagram K →ₗ[K] (S.WebClass s t →₀ K) :=
  (FreeAlgebra.basisFreeMonoid K S.Layer).constr K fun w => classVec K s t (FreeMonoid.toList w)

variable {K s t}

/-- The value of the class map on a list of layers. -/
theorem classMap_layerProd (d : List S.Layer) :
    classMap K s t (layerProd K d) = classVec K s t d := by
  have h : layerProd K d = FreeAlgebra.basisFreeMonoid K S.Layer (FreeMonoid.ofList d) := by
    simp [layerProd, FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid,
      FreeMonoid.lift_apply]
  rw [h, classMap, Module.Basis.constr_basis]
  rfl

/-- A web goes to its class. -/
theorem classVec_web (d : S.Web s t) :
    classVec K s t d.1 = Finsupp.single (Quot.mk _ d) 1 :=
  dif_pos d.2

/-- Lists of layers that differ by a move inside a web have one class. -/
theorem classMap_move {l r s' t' : List S.Colour} {x y below above : List S.Layer}
    (hm : S.IsotopyMove s' t' x y) (hb : S.IsWeb s (l ++ s' ++ r) below)
    (ha : S.IsWeb (l ++ t' ++ r) t above) :
    classMap K s t (layerProd K (below ++ whiskLayers l r x ++ above)) =
      classMap K s t (layerProd K (below ++ whiskLayers l r y ++ above)) := by
  obtain ⟨hx, hy⟩ := hm.isWeb
  have hd : S.IsWeb s t (below ++ whiskLayers l r x ++ above) :=
    (hb.append (hx.whisk l r)).append ha
  have hd' : S.IsWeb s t (below ++ whiskLayers l r y ++ above) :=
    (hb.append (hy.whisk l r)).append ha
  rw [classMap_layerProd, classMap_layerProd, classVec_web ⟨_, hd⟩, classVec_web ⟨_, hd'⟩]
  congr 1
  exact Quot.sound ⟨l, r, s', t', x, y, below, above, hm, hx, hy, hb, ha, rfl, rfl⟩

/-- The difference of the sides of a move, drawn inside combinations of webs, has no class. -/
theorem classMap_generator {l r s' t' : List S.Colour} {x y : List S.Layer} {α β : S.Diagram K}
    (hm : S.IsotopyMove s' t' x y) (hα : α ∈ webSpan K s (l ++ s' ++ r))
    (hβ : β ∈ webSpan K (l ++ t' ++ r) t) :
    classMap K s t (α * whisk K l r (layerProd K x - layerProd K y) * β) = 0 := by
  induction hα using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨below, hb, rfl⟩ := ha
    induction hβ using Submodule.span_induction with
    | mem b hb' =>
      obtain ⟨above, ha, rfl⟩ := hb'
      have e := classMap_move (K := K) hm hb ha
      simp only [layerProd, whiskLayers, List.map_append, List.prod_append] at e
      simp only [layerProd, map_sub, whisk_prod, mul_sub, sub_mul]
      rw [e, sub_self]
    | zero => simp
    | add a b _ _ h h' => rw [mul_add, map_add, h, h', add_zero]
    | smul c a _ h => rw [mul_smul_comm, map_smul, h, smul_zero]
  | zero => simp
  | add a b _ _ h h' => rw [add_mul, add_mul, map_add, h, h', add_zero]
  | smul c a _ h => rw [smul_mul_assoc, smul_mul_assoc, map_smul, h, smul_zero]

/-- The ideal of isotopy alone has no classes. -/
theorem classMap_ideal {m : S.Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (fun _ _ => ∅ : S.Relations K)) () s t) :
    classMap K s t m = 0 := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, r, s', t', ρ, α, β, hρ, -, hα, hβ, rfl⟩ := hx
    rcases hρ with (⟨a, b, hab, rfl⟩ | hR) | ⟨p, g, q, g', c, h₁, h₂, rfl⟩
    · exact classMap_generator hab hα hβ
    · exact absurd hR (Set.notMem_empty _)
    · obtain ⟨-, -, hs, -, -, -, ht⟩ := h₁
      rw [isDiag_nil_iff] at ht
      have hm : S.IsotopyMove s' t' [(p, g, q ++ g'.dom ++ c), (p ++ g.cod ++ q, g', c)]
          [(p ++ g.dom ++ q, g', c), (p, g, q ++ g'.cod ++ c)] := by
        rw [hs, ← ht]
        simpa only [List.append_assoc] using IsotopyMove.exchange (S := S) p g q g' c
      simpa [layerProd] using classMap_generator hm hα hβ
  | zero => simp
  | add a b _ _ h h' => rw [map_add, h, h', add_zero]
  | smul c a _ h => rw [map_smul, h, smul_zero]

end PlanarWebSignature

namespace PlanarWebCategory

open PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature}
  {s t : PlanarWebCategory S (fun _ _ => ∅ : S.Relations K)}

/-- The classes of a morphism of free webs. -/
def toClasses : (s ⟶ t) →ₗ[K] (S.WebClass s.word t.word →₀ K) :=
  Submodule.liftQ _ ((classMap K s.word t.word).comp (webSpan K s.word t.word).subtype)
    fun _ hm => classMap_ideal hm

/-- The classes of a combination of lists of layers. -/
theorem toClasses_homMk (m : S.Diagram K) (hm : m ∈ webSpan K s.word t.word) :
    toClasses (homMk m hm : s ⟶ t) = classMap K s.word t.word m :=
  rfl

/-- The morphism of a combination of classes. -/
def ofClasses : (S.WebClass s.word t.word →₀ K) →ₗ[K] (s ⟶ t) :=
  Finsupp.linearCombination K ofWebClass

/-- With no relations besides isotopy the morphisms from `s` to `t` are the formal linear
combinations of the isotopy classes of webs from `s` to `t`. -/
def freeEquiv : (s ⟶ t) ≃ₗ[K] (S.WebClass s.word t.word →₀ K) :=
  LinearEquiv.ofLinearMap toClasses ofClasses
    (by
      refine Finsupp.lhom_ext fun c a => ?_
      rw [LinearMap.comp_apply, ofClasses, Finsupp.linearCombination_single, map_smul,
        LinearMap.id_apply]
      refine (congrArg (a • ·) ?_).trans (Finsupp.smul_single_one c a)
      revert c
      rintro ⟨d⟩
      exact (toClasses_homMk _ _).trans ((classMap_layerProd _).trans (classVec_web d)))
    (by
      refine LinearMap.ext fun f => ?_
      obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
      change ofClasses (classMap K s.word t.word m) = homMk m hm
      induction hm using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨d, hd, rfl⟩ := hx
        change ofClasses (classMap K s.word t.word (layerProd K d)) = _
        rw [classMap_layerProd, classVec_web ⟨d, hd⟩]
        exact (Finsupp.linearCombination_single _ _ _).trans (one_smul K _)
      | zero => rw [map_zero, map_zero]; exact Hom₂.mk_zero.symm
      | add a b ha hb iha ihb =>
        rw [map_add, map_add, iha, ihb]
        exact (Hom₂.mk_add ha hb).symm
      | smul c a ha iha =>
        rw [map_smul, map_smul, iha]
        exact (Hom₂.mk_smul c ha).symm)

/-- The equivalence sends a web to its class. -/
theorem freeEquiv_ofWebClass (c : S.WebClass s.word t.word) :
    freeEquiv (ofWebClass c : s ⟶ t) = Finsupp.single c 1 := by
  induction c using Quot.ind with
  | _ d => exact (toClasses_homMk _ _).trans ((classMap_layerProd _).trans (classVec_web d))

end PlanarWebCategory

end

end Skein
