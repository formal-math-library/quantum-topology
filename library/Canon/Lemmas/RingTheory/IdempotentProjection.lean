import Canon.Lemmas.RingTheory.IdempotentBaseChange

/-!
# Projections to factors

A surjection of rings whose kernel is killed by an idempotent going to one is the projection to a
factor, like those of a finite product.

## Main definitions

* `RingHom.IsIdempotentProjection`.

## Main results

* `RingHom.isIdempotentProjection_of_bijective`: the projections of a product.
* `RingHom.IsIdempotentProjection.flat`: flatness.
-/

universe u

noncomputable section

/-- `f` is a projection to the factor that an idempotent cuts out. -/
def RingHom.IsIdempotentProjection {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) : Prop :=
  Function.Surjective f ∧ ∃ e, IsIdempotentElem e ∧ f e = 1 ∧ ∀ a, f a = 0 → e * a = 0

/-- The projections of a finite product of rings are cut out by idempotents. -/
theorem RingHom.isIdempotentProjection_of_bijective {ι : Type*} {R : Type*}
    [CommRing R] {S : ι → Type*} [∀ i, CommRing (S i)] (π : ∀ i, R →+* S i)
    (h : Function.Bijective fun a i => π i a) (i : ι) : (π i).IsIdempotentProjection := by
  classical
  obtain ⟨e, he⟩ := h.2 (Pi.single i 1)
  have he' : ∀ j, π j e = Pi.single i (1 : S i) j := congrFun he
  have hei : π i e = 1 := (he' i).trans (Pi.single_eq_same _ _)
  refine ⟨fun x => ⟨_, (congrFun (h.2 (Pi.single i x)).choose_spec i).trans (Pi.single_eq_same _ _)⟩,
    e, h.1 (funext fun j => ?_), hei, fun a ha => h.1 (funext fun j => ?_)⟩ <;>
    simp only [map_mul, map_zero] <;> obtain rfl | hj := eq_or_ne j i
  · rw [hei, mul_one]
  · rw [he', Pi.single_eq_of_ne hj, mul_zero]
  · rw [ha, mul_zero]
  · rw [he', Pi.single_eq_of_ne hj, zero_mul]

/-- Such a projection is flat. -/
theorem RingHom.IsIdempotentProjection.flat {R S : Type u} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsIdempotentProjection) : f.Flat :=
  let ⟨hs, _, h₁, h₂, h₃⟩ := hf
  RingHom.flat_of_surjective_idempotent hs h₁ h₂ h₃

end
