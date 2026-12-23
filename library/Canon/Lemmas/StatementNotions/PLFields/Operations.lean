/-
The operations on fields: disjoint unions, gluing, products.
-/
import Canon.StatementNotions.PLFields

/-!
# Operations on fields

The pull-back relation of a system of fields gives the operations of the usual description: fields
on a disjoint union are pairs of fields, fields on a glued manifold that split along the seam are
the fields on the cut manifold with equal restrictions to the two copies of the seam, and product
fields are natural.
-/

open Set

noncomputable section

namespace PLBlob.SystemOfFields

variable {n k : ℕ} (S : SystemOfFields n)

/-- A field is determined by its pull-back along a surjective map. -/
theorem eq_of_restricts_surjective {Z X : Manifold k} {f : Z → X}
    (hf : Function.Surjective f) {x x' : S.Field X} {z : S.Field Z}
    (h : S.Restricts f x z) (h' : S.Restricts f x' z) : x = x' :=
  S.restricts_unique (S.restricts_id x)
    (S.restricts_of_range_eq (injOn_id _) (by simp [hf.range_eq]) h' h (S.restricts_id x'))

section sum

variable {X Y Z : Manifold k} {i : X → Z} {j : Y → Z}

/-- A field on a disjoint union is determined by its restrictions to the summands. -/
theorem eq_of_restricts_summands (h : Manifold.IsSum i j) {z z' : S.Field Z} {x : S.Field X}
    {y : S.Field Y} (hx : S.Restricts i z x) (hy : S.Restricts j z y) (hx' : S.Restricts i z' x)
    (hy' : S.Restricts j z' y) : z = z' :=
  S.restricts_unique (S.restricts_id z) (S.restricts_sum (f := id) h hx' hy' hx hy) |>.trans rfl

/-- Fields on a disjoint union are pairs of fields. -/
def sumEquiv (h : Manifold.IsSum i j) : S.Field Z ≃ S.Field X × S.Field Y :=
  .symm <| .ofBijective (fun p => (S.exists_sum h p.1 p.2).choose) <| by
    have spec := fun p : S.Field X × S.Field Y => (S.exists_sum h p.1 p.2).choose_spec
    refine ⟨fun p q hpq => ?_, fun z => ?_⟩
    · have hp := spec p
      have hq := spec q
      dsimp only at hpq
      rw [hpq] at hp
      exact Prod.ext (S.restricts_unique hp.1 hq.1) (S.restricts_unique hp.2 hq.2)
    · obtain ⟨x, hx⟩ := S.exists_restricts_summand h z
      obtain ⟨y, hy⟩ := S.exists_restricts_summand ⟨h.isPL_right, h.isPL_left, h.injective_right,
        h.injective_left, h.isCompl_range.symm⟩ z
      exact ⟨(x, y), S.eq_of_restricts_summands h (spec (x, y)).1 (spec (x, y)).2 hx hy⟩

theorem restricts_sumEquiv_symm (h : Manifold.IsSum i j) (p : S.Field X × S.Field Y) :
    S.Restricts i ((S.sumEquiv h).symm p) p.1 ∧ S.Restricts j ((S.sumEquiv h).symm p) p.2 :=
  (S.exists_sum h p.1 p.2).choose_spec

theorem restricts_left (h : Manifold.IsSum i j) (z : S.Field Z) :
    S.Restricts i z (S.sumEquiv h z).1 := by
  simpa using (S.restricts_sumEquiv_symm h (S.sumEquiv h z)).1

theorem restricts_right (h : Manifold.IsSum i j) (z : S.Field Z) :
    S.Restricts j z (S.sumEquiv h z).2 := by
  simpa using (S.restricts_sumEquiv_symm h (S.sumEquiv h z)).2

end sum

section glue

variable {X W : Manifold (k + 1)} (g : Gluing X W)

/-- The restrictions of the field `x` to the two copies of the seam exist and agree. -/
def Agrees (x : S.Field X) : Prop :=
  ∃ y, S.Restricts (X.incl ∘ g.fst) x y ∧ S.Restricts (X.incl ∘ g.snd) x y

/-- A field glues if and only if its restrictions to the two copies of the seam agree. -/
theorem exists_restricts_proj_iff (x : S.Field X) :
    (∃ w, S.Restricts g.proj w x) ↔ S.Agrees g x := by
  refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨y, hy, hy'⟩ => S.exists_glue g x y hy hy'⟩
  obtain ⟨y, hy⟩ := S.exists_restricts_seam g w x hw
  refine ⟨y, hy, S.restricts_of_comp (X.isPL_incl.comp g.isPL_snd) hw ?_⟩
  have h : g.proj ∘ X.incl ∘ g.fst = g.proj ∘ X.incl ∘ g.snd :=
    funext fun p => (g.proj_eq_iff _ _).2 (.inr ⟨p, .inl ⟨rfl, rfl⟩⟩)
  have h' := S.restricts_comp hw hy
  rwa [h] at h'

/-- The **gluing map**: the fields on `X` with equal restrictions to the two copies of the seam
are the fields on `W` that split along the seam. -/
def glueEquiv : {x // S.Agrees g x} ≃ {w // ∃ x, S.Restricts g.proj w x} :=
  .ofBijective (fun x => ⟨((S.exists_restricts_proj_iff g x).2 x.2).choose, x,
    ((S.exists_restricts_proj_iff g x).2 x.2).choose_spec⟩) <| by
    have spec := fun x : {x // S.Agrees g x} =>
      ((S.exists_restricts_proj_iff g x).2 x.2).choose_spec
    refine ⟨fun x y hxy => Subtype.ext ?_, fun ⟨w, x, hx⟩ =>
      ⟨⟨x, (S.exists_restricts_proj_iff g x).1 ⟨w, hx⟩⟩, Subtype.ext ?_⟩⟩
    · have hx := spec x
      have := congrArg Subtype.val hxy
      dsimp only at this
      rw [this] at hx
      exact S.restricts_unique hx (spec y)
    · exact S.eq_of_restricts_surjective g.proj_surjective (spec ⟨x, _⟩) hx

theorem restricts_glueEquiv (x : {x // S.Agrees g x}) : S.Restricts g.proj (S.glueEquiv g x) x :=
  ((S.exists_restricts_proj_iff g x).2 x.2).choose_spec

end glue

section product

variable {Y Y' : Manifold k} {E E' : Manifold (k + 1)} {π : E → Y} {π' : E' → Y'}

/-- **Product fields** are natural: a homeomorphism that preserves the fibres takes the product of
a field to the product of its image. -/
theorem restricts_product_map (e : E.Homeo E') (f : Y.Homeo Y') (h : ∀ p, π' (e p) = f (π p))
    {y : S.Field Y} {x : S.Field E} (hx : S.Restricts π y x) :
    S.Restricts π' (S.map f y) (S.map e x) := by
  have h' := S.restricts_comp (S.restricts_comp (S.restricts_map f y) hx) (S.restricts_map_symm e x)
  have : (f ∘ π) ∘ e.symm = π' := funext fun p => by
    rw [Function.comp_apply, Function.comp_apply, ← h, e.apply_symm_apply]
  rwa [this] at h'

end product

end PLBlob.SystemOfFields

end
