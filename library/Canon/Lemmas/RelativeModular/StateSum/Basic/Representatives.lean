/-
The simple objects of a degree and a system of representatives.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.SphericalBasicData
import Canon.RelativeModular.Spherical.StateSum

/-!
# Representatives of the simple objects of a degree

In a system of representatives two isomorphic members are equal, duality is an involution of the
members, and outside `X` every simple object of a degree is isomorphic to a member, a summand of its
decomposition. The members have basic data when those isomorphic to their duals have the
Frobenius–Schur indicator `1`. Every relative spherical category has a system.

## Main results

* `RelativeModular.RepresentativeSystem.mem`,
  `RelativeModular.RepresentativeSystem.eq_of_iso`,
  `RelativeModular.RepresentativeSystem.exists_iso`.
* `RelativeModular.RepresentativeSystem.mem_reps_iff`: the members of a degree.
* `RelativeModular.RepresentativeSystem.existsUnique_mem_reps`: every simple object of a degree
  outside `X` has exactly one representative.
* `RelativeModular.RepresentativeSystem.star`: the involution of the members.
* `RelativeModular.RepresentativeSystem.nonempty_basicData_iff`: when they have basic data.
* `RelativeModular.IsRelativeSpherical.nonempty_representativeSystem`: systems exist.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open FurtherTheorems.RelativeSpherical (exists_iso_of_isBilimit)

universe w₁ w v u

namespace RelativeModular

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  {d : C → k}

/-- The members of a degree are simple objects of that degree. -/
theorem RepresentativeSystem.mem (A : RepresentativeSystem k 𝒞 X) (g : G) (V : C)
    (hV : V ∈ A.reps g) : 𝒞 g V ∧ ModifiedTrace.IsSimple k V :=
  ⟨A.mem_degree g V hV, A.isSimple g V hV⟩

/-- Two isomorphic members of a degree are equal. -/
theorem RepresentativeSystem.eq_of_iso (A : RepresentativeSystem k 𝒞 X) (g : G) (V : C)
    (hV : V ∈ A.reps g) (W : C) (hW : W ∈ A.reps g) (e : V ≅ W) : V = W :=
  by_contra fun hne => (A.mem g V hV).2.id_ne_zero
    (by rw [← e.hom_inv_id, A.hom_eq_zero g V hV W hW hne e.hom, zero_comp])

/-- A simple object of a degree outside `X` is isomorphic to a member of that degree. -/
theorem RepresentativeSystem.exists_iso (A : RepresentativeSystem k 𝒞 X) (g : G) (hg : g ∉ X)
    (V : C) (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) :
    ∃ W ∈ A.reps g, Nonempty (V ≅ W) := by
  obtain ⟨n, W, b, hb, ⟨hl⟩, hW⟩ := A.exists_decomposition g hg V hV
  obtain ⟨i, hi⟩ := exists_iso_of_isBilimit hs hl hb
  exact ⟨W i, hW i, hi⟩

/-- **The set `I^g`.** The members of degree `g` are the objects `V_i` of all degrees that lie in
`𝒞 g`. -/
theorem RepresentativeSystem.mem_reps_iff (A : RepresentativeSystem k 𝒞 X) {g : G} {V : C} :
    V ∈ A.reps g ↔ (∃ i : Σ g, A.reps g, (i.2 : C) = V) ∧ 𝒞 g V := by
  refine ⟨fun hV => ⟨⟨⟨g, V, hV⟩, rfl⟩, A.mem_degree g V hV⟩, ?_⟩
  rintro ⟨⟨⟨h, V, hV⟩, rfl⟩, hg⟩
  obtain ⟨_, hA⟩ := A.exists_isRelativeSpherical
  obtain rfl : h = g := by_contra fun hne => (A.mem h V hV).2.id_ne_zero
    (hA.grading.eq_zero_of_ne (A.mem h V hV).1 hg hne _)
  exact hV

/-- **Representatives.** A simple object of a degree outside `X` is isomorphic to exactly one member
of that degree. -/
theorem RepresentativeSystem.existsUnique_mem_reps (A : RepresentativeSystem k 𝒞 X) {g : G}
    (hg : g ∉ X) {V : C} (hV : 𝒞 g V) (hs : ModifiedTrace.IsSimple k V) :
    ∃! W, W ∈ A.reps g ∧ Nonempty (V ≅ W) := by
  obtain ⟨W, hW, ⟨e⟩⟩ := A.exists_iso g hg V hV hs
  exact ⟨W, ⟨hW, ⟨e⟩⟩, fun W' ⟨hW', ⟨f⟩⟩ => A.eq_of_iso g W' hW' W hW (f.symm ≪≫ e)⟩

/-- The involution `i ↦ i*` of the members: `i*` is the member isomorphic to the dual of `i`. -/
noncomputable def RepresentativeSystem.star (A : RepresentativeSystem k 𝒞 X) (i : Σ g, A.reps g) :
    Σ g, A.reps g :=
  ⟨-i.1, (A.exists_dual i.1 i.2 i.2.2).choose, (A.exists_dual i.1 i.2 i.2.2).choose_spec.1⟩

/-- The involution takes the members of a degree to those of the opposite degree. -/
theorem RepresentativeSystem.star_fst (A : RepresentativeSystem k 𝒞 X) (i : Σ g, A.reps g) :
    (A.star i).1 = -i.1 :=
  rfl

/-- The member `i*` is isomorphic to the dual of `i`. -/
theorem RepresentativeSystem.nonempty_star_iso (A : RepresentativeSystem k 𝒞 X)
    (i : Σ g, A.reps g) : Nonempty (((A.star i).2 : C) ≅ ((i.2 : C)ᘁ : C)) :=
  (A.exists_dual i.1 i.2 i.2.2).choose_spec.2.map Iso.symm

/-- There is no non-zero morphism between two different members of all degrees. -/
theorem RepresentativeSystem.hom_eq_zero_of_ne (A : RepresentativeSystem k 𝒞 X)
    {i j : Σ g, A.reps g} (hij : i ≠ j) (f : (i.2 : C) ⟶ j.2) : f = 0 := by
  obtain ⟨g, V, hV⟩ := i
  obtain ⟨h, W, hW⟩ := j
  rcases eq_or_ne g h with rfl | hne
  · exact A.hom_eq_zero g V hV W hW (fun e => hij (by subst e; rfl)) f
  · obtain ⟨_, hA⟩ := A.exists_isRelativeSpherical
    exact hA.grading.eq_zero_of_ne (A.mem_degree g V hV) (A.mem_degree h W hW) hne f

/-- Isomorphic members of all degrees are equal. -/
theorem RepresentativeSystem.index_eq_of_iso (A : RepresentativeSystem k 𝒞 X)
    {i j : Σ g, A.reps g} (e : (i.2 : C) ≅ j.2) : i = j :=
  FurtherTheory.BasicData.index_eq_of_iso (k := k) (V := fun i : Σ g, A.reps g => (i.2 : C))
    (fun i => A.isSimple i.1 i.2 i.2.2) (fun _ _ h => A.hom_eq_zero_of_ne h) e

/-- The map `i ↦ i*` is an involution. -/
theorem RepresentativeSystem.star_star (A : RepresentativeSystem k 𝒞 X) (i : Σ g, A.reps g) :
    A.star (A.star i) = i := by
  obtain ⟨e⟩ := A.nonempty_star_iso i
  obtain ⟨e'⟩ := A.nonempty_star_iso (A.star i)
  obtain ⟨w, -⟩ := FurtherTheory.existsUnique_familyIso e
  exact A.index_eq_of_iso (e' ≪≫ w.symm)

/-- **Basic data.** The members of a system have the basic data of the source exactly when those
isomorphic to their duals have the Frobenius–Schur indicator `1`. -/
theorem RepresentativeSystem.nonempty_basicData_iff (A : RepresentativeSystem k 𝒞 X) :
    Nonempty (FurtherTheory.BasicData k fun i : Σ g, A.reps g => (i.2 : C)) ↔
      ∀ g, ∀ V ∈ A.reps g, Nonempty (V ≅ (Vᘁ : C)) → FrobeniusSchur.indicator k 2 V = 1 := by
  refine ⟨fun ⟨D⟩ g V hV ⟨u⟩ =>
    D.indicator_eq_one (A.isSimple g V hV) (i := ⟨g, V, hV⟩) (Iso.refl V) u, fun h => ?_⟩
  refine (FurtherTheory.nonempty_basicData_iff (fun i => A.isSimple i.1 i.2 i.2.2)
    (fun _ _ hij => A.hom_eq_zero_of_ne hij) fun i => ?_).2 fun i ⟨u⟩ =>
      ⟨u, (FurtherTheorems.RelativeSpherical.pairing_eq_iff_indicator (A.isSimple i.1 i.2 i.2.2) u).2
        (h i.1 i.2 i.2.2 ⟨u⟩)⟩
  obtain ⟨w, -⟩ := FurtherTheory.existsUnique_familyIso (A.nonempty_star_iso i).some
  exact ⟨A.star i, ⟨w⟩⟩

/-- A relative spherical category has a system of representatives. -/
theorem IsRelativeSpherical.nonempty_representativeSystem (h : IsRelativeSpherical k 𝒞 X d) :
    Nonempty (RepresentativeSystem k 𝒞 X) := by
  obtain ⟨I, V, hs, h0, hI⟩ := h.exists_family
  refine ⟨{
    exists_isRelativeSpherical := ⟨d, h⟩
    reps := fun g => {W | g ∉ X ∧ 𝒞 g W ∧ ∃ i, V i = W}
    mem_degree := fun g W hW => hW.2.1
    isSimple := fun g W ⟨_, _, i, hi⟩ => hi ▸ (hs i).1
    hom_eq_zero := ?_
    exists_dual := ?_
    finite := fun g hg => ?_
    exists_decomposition := fun g hg W hW => ?_ }⟩
  · rintro g _ ⟨-, -, i, rfl⟩ _ ⟨-, -, j, rfl⟩ hne
    exact h0 i j fun hij => hne (congrArg V hij)
  · rintro g _ ⟨hg, hi, i, rfl⟩
    have hd := h.isTrivalentAmbidextrous.rightDual_mem _ (hs i)
    have hg' : -g ∉ X := fun h' => hg (by rw [← h.small.1]; exact h')
    obtain ⟨n, s, b, hb, ⟨hl⟩⟩ := (hI _ hg').2 _ (h.grading.rightDual_mem hi)
    obtain ⟨q, hq⟩ := exists_iso_of_isBilimit hd.1 hl hb
    exact ⟨_, ⟨hg', (s q).2, s q, rfl⟩, hq⟩
  · refine ((hI g hg).1.image V).subset ?_
    rintro _ ⟨-, hW, i, rfl⟩
    exact ⟨i, hW, rfl⟩
  · obtain ⟨n, s, b, hb, hl⟩ := (hI g hg).2 W hW
    exact ⟨n, _, b, hb, hl, fun q => ⟨hg, (s q).2, s q, rfl⟩⟩

end RelativeModular
