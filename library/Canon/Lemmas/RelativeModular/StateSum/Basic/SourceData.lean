/-
Systems of representatives are the basic data of the source, sorted by degree.
-/
import Canon.Lemmas.RelativeModular.StateSum.Basic.Representatives

/-!
# Systems of representatives and basic data

In a relative spherical category the source takes basic data `{V_i, w_i}` and the sets `I^g` of the
indices of each degree.  For `g` outside `X` the set `I^g` is finite and every object of degree `g`
is a direct sum of finitely many `V_i` with `i ∈ I^g`.  A system of representatives records the same
by its sets of objects, without the isomorphisms `w_i`, which exist when the members isomorphic to
their duals have the Frobenius–Schur indicator `1`.

## Main results

* `RelativeModular.IsRelativeSpherical.exists_representativeSystem_iff`: the systems are the basic
  data.
-/

open CategoryTheory CategoryTheory.Limits

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- Isomorphic simple objects have the same degree. -/
private theorem degree_eq_of_iso (h𝒞 : IsGrading 𝒞) {V W : C} {g h : G}
    (hs : ModifiedTrace.IsSimple k V) (hV : 𝒞 g V) (hW : 𝒞 h W) (e : V ≅ W) : g = h :=
  by_contra fun hne => hs.id_ne_zero (by
    rw [← e.hom_inv_id, h𝒞.eq_zero_of_ne hV hW hne e.hom, zero_comp])

/-- **Systems of representatives are basic data.**  In a relative spherical category the sets `R g`
of objects are those of a system of representatives in which the members isomorphic to their duals
have the Frobenius–Schur indicator `1` exactly when there are basic data `V i`, `w_i` on objects
that have degrees, such that `R g` consists of the `V i` of degree `g` and, for `g`
outside `X`, these are finitely many and every object of degree `g` is a direct sum of finitely many
of them. -/
theorem IsRelativeSpherical.exists_representativeSystem_iff (hC : IsRelativeSpherical k 𝒞 X d)
    (R : G → Set C) :
    ((∃ A : RepresentativeSystem k 𝒞 X, A.reps = R) ∧
      ∀ g, ∀ V ∈ R g, Nonempty (V ≅ (Vᘁ : C)) → FrobeniusSchur.indicator k 2 V = 1) ↔
      ∃ (I : Type max w₁ u) (V : I → C), Nonempty (FurtherTheory.BasicData k V) ∧
        (∀ i, ∃ g, 𝒞 g (V i)) ∧ (∀ g, R g = V '' {i | 𝒞 g (V i)}) ∧
        ∀ g, g ∉ X → {i | 𝒞 g (V i)}.Finite ∧ ∀ W : C, 𝒞 g W →
          ∃ (n : ℕ) (s : Fin n → {i | 𝒞 g (V i)}) (b : Bicone fun q => V (s q)),
            b.pt = W ∧ Nonempty b.IsBilimit := by
  have h𝒞 := hC.grading
  constructor
  · rintro ⟨⟨A, rfl⟩, hν⟩
    obtain ⟨D⟩ := A.nonempty_basicData_iff.2 hν
    have hdeg : ∀ i : Σ g, A.reps g, ∀ g, 𝒞 g (i.2 : C) → i.1 = g := fun i g hi =>
      degree_eq_of_iso h𝒞 (D.isSimple i) (A.mem_degree _ _ i.2.2) hi (Iso.refl _)
    refine ⟨Σ g, A.reps g, fun i => i.2, ⟨D⟩, fun i => ⟨i.1, A.mem_degree _ _ i.2.2⟩,
      fun g => Set.ext fun W => ⟨fun hW => ⟨⟨g, W, hW⟩, A.mem_degree g W hW, rfl⟩, ?_⟩,
      fun g hg => ⟨?_, fun W hW => ?_⟩⟩
    · rintro ⟨⟨h, W, hW⟩, hi, rfl⟩
      obtain rfl := hdeg ⟨h, W, hW⟩ g hi
      exact hW
    · have := (A.finite g hg).to_subtype
      refine (Set.finite_range fun W : A.reps g => (⟨g, W⟩ : Σ g, A.reps g)).subset ?_
      rintro ⟨h, W⟩ hi
      obtain rfl := hdeg ⟨h, W⟩ g hi
      exact ⟨W, rfl⟩
    · obtain ⟨n, s, b, hb, hl, hs⟩ := A.exists_decomposition g hg W hW
      exact ⟨n, fun q => ⟨⟨g, s q, hs q⟩, A.mem_degree g _ (hs q)⟩, b, hb, hl⟩
  · rintro ⟨I, V, ⟨D⟩, hV, hR, hX⟩
    have hR' : ∀ {g W}, W ∈ R g ↔ ∃ i, 𝒞 g (V i) ∧ V i = W := fun {g W} => by
      rw [hR]
      rfl
    refine ⟨⟨{
      exists_isRelativeSpherical := ⟨d, hC⟩
      reps := R
      mem_degree := ?_
      isSimple := ?_
      hom_eq_zero := ?_
      exists_dual := ?_
      finite := fun g hg => ?_
      exists_decomposition := fun g hg W hW => ?_ }, rfl⟩, ?_⟩
    · rintro g _ h
      obtain ⟨i, hi, rfl⟩ := hR'.1 h
      exact hi
    · rintro g _ h
      obtain ⟨i, hi, rfl⟩ := hR'.1 h
      exact D.isSimple i
    · intro g _ h _ h' hne
      obtain ⟨i, hi, rfl⟩ := hR'.1 h
      obtain ⟨j, hj, rfl⟩ := hR'.1 h'
      exact D.hom_eq_zero i j fun hij => hne (congrArg V hij)
    · intro g _ h
      obtain ⟨i, hi, rfl⟩ := hR'.1 h
      have e : V (D.star i) ≅ _ := D.iso (D.star i) i (D.star_star i)
      obtain ⟨g', hg'⟩ := hV (D.star i)
      obtain rfl := degree_eq_of_iso h𝒞 (D.isSimple _) hg' (h𝒞.rightDual_mem hi) e
      exact ⟨_, hR'.2 ⟨_, hg', rfl⟩, ⟨e.symm⟩⟩
    · rw [hR]
      exact (hX g hg).1.image V
    · obtain ⟨n, s, b, hb, hl⟩ := (hX g hg).2 W hW
      exact ⟨n, _, b, hb, hl, fun q => hR'.2 ⟨s q, (s q).2, rfl⟩⟩
    · rintro g _ h ⟨u⟩
      obtain ⟨i, -, rfl⟩ := hR'.1 h
      exact D.indicator_eq_one (D.isSimple i) (Iso.refl _) u

end RelativeModular
