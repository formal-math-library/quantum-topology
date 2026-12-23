import Canon.Lemmas.CobordismProgram.Bisimplicial.DiagonalMono
import Canon.Lemmas.StableMappingClass.GroupCompletion.HomologyTrivial

/-!
# Classes of inclusions closed under attaching

Inclusions of subcomplexes that are weak homotopy equivalences and inclusions that are trivial in
homology share five closure properties. An argument by cells that uses only these properties proves
both at once.

## Main definitions

* `StableMappingClass.AttachingStable`: the closure properties of a class of inclusions.

## Main results

* `StableMappingClass.attachingStable_homology`: trivial inclusions in homology are such a class.
* `StableMappingClass.attachingStable_weakEquivalence`: so are weak homotopy equivalences.
* `StableMappingClass.AttachingStable.unions_le`: a union of pieces, all of whose intersections
  contain a common piece up to the class, contains that piece up to the class.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat

namespace StableMappingClass

/-- A class of inclusions of subcomplexes closed under composition, two out of three, excision,
attaching of families and increasing unions. -/
structure AttachingStable (R : ∀ {K : SSet.{u}}, K.Subcomplex → K.Subcomplex → Prop) : Prop where
  /-- Identities are in the class. -/
  refl : ∀ {K : SSet.{u}} (A : K.Subcomplex), R A A
  /-- Composites are in the class. -/
  trans : ∀ {K : SSet.{u}} {A B C : K.Subcomplex}, R A B → R B C → R A C
  /-- The second of two inclusions is in the class when the first and the composite are. -/
  of_left : ∀ {K : SSet.{u}} {A B C : K.Subcomplex}, R A B → R A C → B ≤ C → R B C
  /-- A subcomplex may be added. -/
  union : ∀ {K : SSet.{u}} {A C : K.Subcomplex}, R (A ⊓ C) C → R A (A ⊔ C)
  /-- Attaching a family of pieces. -/
  attach : ∀ {K : SSet.{u}} {A B : K.Subcomplex} {ι : Type u} {Q : ι → SSet.{u}} (_ : A ≤ B)
    (φ : ∀ i, Q i ⟶ K) (_ : ∀ i l z, (φ i).app l z ∈ B.obj l)
    (_ : ∀ l x, x ∈ B.obj l → x ∈ A.obj l ∨ ∃ i z, (φ i).app l z = x)
    (_ : ∀ l i (z : (Q i).obj l) i' (z' : (Q i').obj l), (φ i).app l z ∉ A.obj l →
      (φ i).app l z = (φ i').app l z' → (⟨i, z⟩ : Σ j, (Q j).obj l) = ⟨i', z'⟩)
    (_ : ∀ i, R (A.preimage (φ i)) ⊤), R A B
  /-- Increasing unions are in the class. -/
  chain : ∀ {K : SSet.{u}} (S : ℕ → K.Subcomplex) (_ : ∀ m, S m ≤ S (m + 1))
    (_ : ∀ l (x : K.obj l), ∃ m, x ∈ (S m).obj l) (_ : ∀ m, R (S m) (S (m + 1))), R (S 0) ⊤

/-- Inclusions that are trivial in homology are closed under attaching. -/
theorem attachingStable_homology (k : Type u) [CommRing k] :
    AttachingStable (fun {K : SSet.{u}} (A B : K.Subcomplex) => IsHomologyTrivial k A B) where
  refl := .refl
  trans := .trans
  of_left := .of_left
  union := .union
  attach := .attach
  chain := .chain

/-- The inclusion is a weak homotopy equivalence. -/
def IsWeaklyTrivial {K : SSet.{u}} (A B : K.Subcomplex) : Prop :=
  ∃ h : A ≤ B, IsWeakEquivalence (SSet.Subcomplex.homOfLE h)

/-- A whole simplicial set: the inclusion in it is that in the largest subcomplex. -/
theorem isWeaklyTrivial_top_iff {K : SSet.{u}} (A : K.Subcomplex) :
    IsWeaklyTrivial A ⊤ ↔ IsWeakEquivalence A.ι := by
  refine ⟨fun ⟨h, hw⟩ => ?_, fun hw => ⟨le_top, ?_⟩⟩
  · exact hw.comp (isWeakEquivalence_of_isIso (SSet.Subcomplex.topIso K).hom)
  · exact (isWeakEquivalence_of_isIso (SSet.Subcomplex.topIso K).hom).of_comp_right hw

/-- A family of pieces lifts relative to the subcomplex they are attached to against every map
against which all the preimages lift. -/
theorem hasLiftingProperty_homOfLE_of_attach_family {K : SSet.{u}} {A B : K.Subcomplex} {ι : Type u}
    {Q : ι → SSet.{u}} (hAB : A ≤ B) (φ : ∀ i, Q i ⟶ K)
    (hφ : ∀ i l z, (φ i).app l z ∈ B.obj l)
    (hcover : ∀ l x, x ∈ B.obj l → x ∈ A.obj l ∨ ∃ i z, (φ i).app l z = x)
    (hinj : ∀ l i (z : (Q i).obj l) i' (z' : (Q i').obj l), (φ i).app l z ∉ A.obj l →
      (φ i).app l z = (φ i').app l z' → (⟨i, z⟩ : Σ j, (Q j).obj l) = ⟨i', z'⟩)
    {E T : SSet.{u}} (p : E ⟶ T) [∀ i, HasLiftingProperty (A.preimage (φ i)).ι p] :
    HasLiftingProperty (SSet.Subcomplex.homOfLE hAB) p := by
  classical
  refine ⟨fun {a b} sq => ?_⟩
  let φ' : ∀ i, Q i ⟶ (B : SSet.{u}) := fun i =>
    SSet.Subcomplex.lift (φ i) (by rintro l - ⟨z, rfl⟩; exact hφ i l z)
  have sq' : ∀ i, CommSq (A.fromPreimage (φ i) ≫ a) (A.preimage (φ i)).ι p (φ' i ≫ b) := fun i =>
    ⟨by rw [Category.assoc, sq.w]; rfl⟩
  have key : ∀ i l (z : (Q i).obj l) (h : (φ i).app l z ∈ A.obj l),
      (sq' i).lift.app l z = a.app l ⟨(φ i).app l z, h⟩ := fun i l z h =>
    congrArg (fun g : (A.preimage (φ i) : SSet.{u}) ⟶ E => g.app l ⟨z, h⟩) (sq' i).fac_left
  have val : ∀ l (x : B.obj l), ∃ e : E.obj l, (∀ h : x.1 ∈ A.obj l, e = a.app l ⟨x.1, h⟩) ∧
      ∀ i z, (φ i).app l z = x.1 → e = (sq' i).lift.app l z := by
    intro l x
    by_cases h : x.1 ∈ A.obj l
    · exact ⟨a.app l ⟨x.1, h⟩, fun _ => rfl, fun i z hz => by
        rw [key i l z (hz ▸ h)]; exact congrArg (a.app l) (Subtype.ext hz.symm)⟩
    · obtain ⟨i, z, hz⟩ := (hcover l x.1 x.2).resolve_left h
      refine ⟨(sq' i).lift.app l z, fun h' => absurd h' h, fun i' z' hz' => ?_⟩
      cases hinj l i z i' z' (hz ▸ h) (hz.trans hz'.symm)
      rfl
  choose v hvA hvP using val
  refine CommSq.HasLift.mk'
    { l := { app := fun l => ↾(v l), naturality := fun l l' θ => ?_ }
      fac_left := ?_
      fac_right := ?_ }
  · ext x
    change v l' ⟨K.map θ x.1, B.map θ x.2⟩ = E.map θ (v l x)
    rcases hcover l x.1 x.2 with h | ⟨i, z, hz⟩
    · rw [hvA l' ⟨K.map θ x.1, B.map θ x.2⟩ (A.map θ h), hvA l x h]
      exact NatTrans.naturality_apply a θ ⟨x.1, h⟩
    · rw [hvP l' _ i ((Q i).map θ z)
        ((NatTrans.naturality_apply (φ i) θ z).trans (congrArg (K.map θ) hz)), hvP l x i z hz]
      exact NatTrans.naturality_apply (sq' i).lift θ z
  · ext l x
    exact hvA l _ x.2
  · ext l x
    change p.app l (v l x) = b.app l x
    rcases hcover l x.1 x.2 with h | ⟨i, z, hz⟩
    · rw [hvA l x h]
      exact congrArg (fun g : (A : SSet.{u}) ⟶ T => g.app l ⟨x.1, h⟩) sq.w
    · rw [hvP l x i z hz]
      exact (congrArg (fun g : Q i ⟶ T => g.app l z) (sq' i).fac_right).trans
        (congrArg (b.app l) (Subtype.ext hz))

/-- Inclusions that are weak homotopy equivalences are closed under attaching. -/
theorem attachingStable_weakEquivalence :
    AttachingStable (fun {K : SSet.{u}} (A B : K.Subcomplex) => IsWeaklyTrivial A B) := by
  have attach : ∀ {K : SSet.{u}} {A B : K.Subcomplex} {ι : Type u} {Q : ι → SSet.{u}} (_ : A ≤ B)
      (φ : ∀ i, Q i ⟶ K) (_ : ∀ i l z, (φ i).app l z ∈ B.obj l)
      (_ : ∀ l x, x ∈ B.obj l → x ∈ A.obj l ∨ ∃ i z, (φ i).app l z = x)
      (_ : ∀ l i (z : (Q i).obj l) i' (z' : (Q i').obj l), (φ i).app l z ∉ A.obj l →
        (φ i).app l z = (φ i').app l z' → (⟨i, z⟩ : Σ j, (Q j).obj l) = ⟨i', z'⟩)
      (_ : ∀ i, IsWeakEquivalence (A.preimage (φ i)).ι), IsWeaklyTrivial A B := by
    intro K A B ι Q hAB φ hφ hcover hinj h
    refine ⟨hAB, isWeakEquivalence_of_hasLiftingProperty_pre fun i _ W _ => ?_⟩
    have := fun j => (h j).hasLiftingProperty_pre i W
    exact hasLiftingProperty_homOfLE_of_attach_family hAB φ hφ hcover hinj _
  refine
    { refl := fun A => ⟨le_rfl, isWeakEquivalence_id _⟩
      trans := fun ⟨h, hw⟩ ⟨h', hw'⟩ => ⟨h.trans h', hw.comp hw'⟩
      of_left := fun ⟨_, hw⟩ ⟨_, hw'⟩ hBC => ⟨hBC, hw.of_comp_left hw'⟩
      union := ?_
      attach := fun hAB φ hφ hcover hinj h => attach hAB φ hφ hcover hinj fun i =>
        (isWeaklyTrivial_top_iff _).1 (h i)
      chain := ?_ }
  · intro K A C ⟨hle, hw⟩
    refine attach (ι := PUnit) (Q := fun _ => (C : SSet.{u})) le_sup_left (fun _ => C.ι)
      (fun _ l z => Or.inr z.2) (fun l x hx => hx.imp id fun hx => ⟨PUnit.unit, ⟨x, hx⟩, rfl⟩)
      (fun l _ z _ z' _ e => congrArg (Sigma.mk PUnit.unit) (Subtype.ext e)) fun _ => ?_
    let e : (A ⊓ C : K.Subcomplex).toSSet ⟶ (A.preimage C.ι : SSet.{u}) :=
      SSet.Subcomplex.lift (SSet.Subcomplex.homOfLE hle) (by rintro l - ⟨z, rfl⟩; exact z.2.1)
    have he : IsWeakEquivalence e := by
      have : ∀ l, IsIso (e.app l) := fun l => (isIso_iff_bijective _).2
        ⟨fun x y h => Subtype.ext (congrArg (fun w => w.1.1) h),
          fun y => ⟨⟨y.1.1, y.2, y.1.2⟩, rfl⟩⟩
      have := NatIso.isIso_of_isIso_app e
      exact isWeakEquivalence_of_isIso e
    exact he.of_comp_left hw
  · intro K S hmono hcov h
    exact (isWeaklyTrivial_top_iff _).2
        (CobordismProgram.Bisimplicial.isWeakEquivalence_ι_of_chain S
      hmono hcov fun m => (h m).choose_spec)

namespace AttachingStable

variable {R : ∀ {K : SSet.{u}}, K.Subcomplex → K.Subcomplex → Prop}

/-- Let pieces be closed under intersection, and let a subcomplex be included in the class in each
piece with mark. Then it is included in the class in every finite union of marked pieces. -/
theorem unions_le (hR : AttachingStable R) {K : SSet.{u}} {σ : Type*} [SemilatticeInf σ]
    (piece : σ → K.Subcomplex) (hinf : ∀ s t, piece (s ⊓ t) = piece s ⊓ piece t)
    (marked : σ → Prop) (hmarked : ∀ s t, marked s → marked t → marked (s ⊓ t))
    (A : K.Subcomplex) (hA : ∀ s, marked s → R A (piece s)) :
    ∀ (L : List σ), L ≠ [] → (∀ s ∈ L, marked s) →
      R A (L.foldr (fun s U => piece s ⊔ U) ⊥) := by
  intro L
  generalize hn : L.length = n
  induction n generalizing L with
  | zero => exact fun h => absurd (List.length_eq_zero_iff.1 hn) h
  | succ n ih =>
    intro _ hL
    obtain ⟨s, L, rfl⟩ : ∃ s L', L = s :: L' := by
      cases L with
      | nil => simp at hn
      | cons s L' => exact ⟨s, L', rfl⟩
    rcases eq_or_ne L [] with rfl | hne
    · simpa using hA s (hL s (by simp))
    · have hdist : ∀ M : List σ, (M.foldr (fun t U => piece t ⊔ U) ⊥) ⊓ piece s =
          (M.map (· ⊓ s)).foldr (fun t U => piece t ⊔ U) ⊥ := by
        intro M
        induction M with
        | nil => simp
        | cons t M ihM =>
          simp only [List.foldr_cons, List.map_cons, ← ihM, hinf]
          ext l x
          exact ⟨fun ⟨h, h'⟩ => h.imp (⟨·, h'⟩) (⟨·, h'⟩), fun h => h.elim
            (fun ⟨a, b⟩ => ⟨Or.inl a, b⟩) (fun ⟨a, b⟩ => ⟨Or.inr a, b⟩)⟩
      have hlen : L.length = n := by simpa using hn
      have h₁ := ih L hlen hne fun t ht => hL t (by simp [ht])
      have h₂ := ih (L.map (· ⊓ s)) (by simp [hlen]) (by simp [hne]) (by
        simp only [List.mem_map]
        rintro _ ⟨t, ht, rfl⟩
        exact hmarked _ _ (hL t (by simp [ht])) (hL s (by simp)))
      rw [← hdist] at h₂
      have h₃ := hR.of_left h₂ (hA s (hL s (by simp))) inf_le_right
      rw [List.foldr_cons, sup_comm]
      exact hR.trans h₁ (hR.union h₃)

end AttachingStable

end StableMappingClass
