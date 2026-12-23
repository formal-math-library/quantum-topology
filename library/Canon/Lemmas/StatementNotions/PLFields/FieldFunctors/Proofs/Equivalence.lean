/-
Functors with boundary, union, gluing and product maps are systems of fields.
-/
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.OfSystem
import Canon.Lemmas.StatementNotions.PLFields.FieldFunctors.Proofs.System

/-!
# Systems of fields and functors

Functors `𝒞_k` with maps for boundaries, disjoint unions, gluings and products that satisfy the laws
of Morrison and Walker are those of a system of fields, with one pull-back relation for all
operations.

## Main results

* `PLBlob.FieldFunctors.exists_fieldMaps_eq`: all functors of fields are those of a system of
  fields.
-/

open Set

noncomputable section

namespace PLBlob

variable {n : ℕ}

/-- Functors of fields are equal if the maps between them are. -/
theorem FieldMaps.ext_heq {F F' : FieldMaps} (h : F.fields = F'.fields)
    (hb : ∀ {k : ℕ} {X : Manifold (k + 1)} {x : F.Field X} {x' : F'.Field X}, HEq x x' →
      HEq (F.bd x) (F'.bd x'))
    (hs : ∀ {k : ℕ} {X Y Z : Manifold k} {i : X → Z} {j : Y → Z} (h : Manifold.IsSum i j)
      {z : F.Field Z} {z' : F'.Field Z}, HEq z z' → HEq (F.sum h z) (F'.sum h z'))
    (hg : ∀ {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) {x : F.Field X} {x' : F'.Field X}
      {w : F.Field W} {w' : F'.Field W}, HEq x x' → HEq w w' → (w ∈ F.glue g x ↔ w' ∈ F'.glue g x'))
    (hp : ∀ {k l : ℕ} {Y : Manifold k} {E : Manifold l} {π : E → Y} (hπ : IsProduct π)
      {y : F.Field Y} {y' : F'.Field Y} {x : F.Field E} {x' : F'.Field E}, HEq y y' → HEq x x' →
        (x ∈ F.product hπ y ↔ x' ∈ F'.product hπ y')) : F = F' := by
  obtain ⟨fields, b, s, g, p⟩ := F
  obtain ⟨fields', b', s', g', p'⟩ := F'
  obtain rfl : fields = fields' := h
  congr 1
  · funext k
    ext X x
    exact eq_of_heq (hb .rfl)
  · funext k X Y Z i j h
    ext z : 1
    exact eq_of_heq (hs h .rfl)
  · funext k X W g x
    exact Part.ext fun w => hg g .rfl .rfl
  · funext k l Y E π hπ y
    exact Part.ext fun x => hp hπ .rfl .rfl

namespace FieldFunctors

/-- The functors of the system of fields with the functors `F` are `F`. -/
theorem fieldMaps_system (F : FieldFunctors n) : F.system.fieldMaps = F.toFieldMaps := by
  refine FieldMaps.ext_heq (funext fun k => CategoryTheory.Functor.ext (fun X => rfl)
    fun X Y e => ?_) (fun {k X x x'} h => ?_) (fun {k X Y Z i j} hs {z z'} h => ?_)
      (fun {k X W} g {x x' w w'} hx hw => ?_) fun {k l Y E π} hπ {y y' x x'} hy hx => ?_
  · ext x
    exact F.system.restricts_homeo_iff.1 (.map (F := F.toFieldMaps) e x)
  · obtain rfl := eq_of_heq h
    exact heq_of_eq (F.system.restricts_incl_iff.1 (.boundary (F := F.toFieldMaps) x))
  · obtain rfl := eq_of_heq h
    exact heq_of_eq ((F.sum_eq_iff hs).2
      ⟨F.system.restricts_left hs z, F.system.restricts_right hs z⟩).symm
  · obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hw
    exact (F.system.mem_glue_fieldMaps_iff g).trans (F.mem_glue_iff g).symm
  · obtain rfl := eq_of_heq hx
    obtain rfl := eq_of_heq hy
    exact (F.system.mem_product_fieldMaps_iff hπ).trans ⟨F.mem_product hπ, .product hπ⟩

/-- **All functors of fields are those of a system of fields**: functors `𝒞_k` with natural boundary
restrictions, isomorphisms for disjoint unions, gluing maps and product maps that are compatible,
such that gluing is surjective up to isotopy and collaring and every field has a string locus. -/
theorem exists_fieldMaps_eq (F : FieldFunctors n) :
    ∃ S : SystemOfFields n, S.fieldMaps = F.toFieldMaps :=
  ⟨F.system, F.fieldMaps_system⟩

end FieldFunctors

end PLBlob

end
