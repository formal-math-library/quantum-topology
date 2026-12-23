/-
The gradings of a pointed category are the homomorphisms out of the group of its objects.
-/
import Canon.Lemmas.RelativeModular.Pointed

/-!
# The gradings of a pointed category

The objects of the pointed category `TensorCat.Pointed b` are the elements of an abelian group `A`.
Its gradings by an abelian group `G`, in which every object has a degree, are the homomorphisms
from `A` to `G`.

## Main results

* `RelativeModular.isGrading_pointed_iff`
-/

universe v

namespace RelativeModular

open CategoryTheory MonoidalCategory TensorCat

variable {A k : Type} [AddCommGroup A] [Field k] {b : Bicharacter A k} {G : Type v}
  [AddCommGroup G]

/-- **The gradings of a pointed category.**  Let every object of the category of the lines
`k_a`, `a ∈ A`, have a degree. The classes of objects of degree `g`, `g ∈ G`, are a grading by `G`
if and only if the degrees are given by a homomorphism `π : A → G`, that is, `k_a` has the degree
`g` if and only if `π a = g`; and `π` is unique. -/
theorem isGrading_pointed_iff (𝒞 : G → ObjectProperty (Pointed b)) (h𝒞 : ∀ x, ∃ g, 𝒞 g x) :
    IsGrading 𝒞 ↔ ∃! π : A →+ G, ∀ g x, 𝒞 g x ↔ π x.deg = g := by
  constructor
  · intro h
    choose d hd using h𝒞
    have hu : ∀ {g x}, 𝒞 g x → d x = g := fun {g x} hg => by
      by_contra hn
      exact Pointed.id_ne_zero x (h.eq_zero_of_ne (hd x) hg hn _)
    refine ⟨AddMonoidHom.mk' (fun a => d ⟨a⟩) fun a a' => hu (h.tensor_mem (hd ⟨a⟩) (hd ⟨a'⟩)),
      fun g x => ⟨hu, fun hg => hg ▸ hd x⟩, fun π hπ => ?_⟩
    ext a
    exact (hπ _ ⟨a⟩).1 (hd ⟨a⟩)
  · rintro ⟨π, hπ, -⟩
    obtain rfl : 𝒞 = fun g x => π x.deg = g := by
      ext g x
      exact hπ g x
    exact Pointed.isGrading_degree b π

end RelativeModular
