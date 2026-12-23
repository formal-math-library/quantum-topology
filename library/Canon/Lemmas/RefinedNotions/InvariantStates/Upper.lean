import Canon.Lemmas.DefectTQFT.RTDefect.UnlikeLines

/-!
# Invariant states of points from which only lines leave

If only lines without walls leave a point, the symmetries of the sphere around it are the braids of
these lines that carry each line to a like one.

## Main results

* `RefinedNotions.InvariantStates.isInvariant_iff_upper`: a state of such a point is invariant exactly
  if these braids do not change it.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid DefectTQFT.RTDefect

noncomputable section

universe v u

namespace RefinedNotions.InvariantStates

section Row

variable {B : Type u} [Category.{v} B] [MonoidalCategory B]

/-- An empty row. -/
theorem unit_eq_orderedTensor {n : ℕ} (h : n = 0) (X : Fin n → B) : 𝟙_ B = orderedTensor X := by
  subst h
  rfl

/-- Without lower ends nothing is bent. -/
theorem bendLower_of_eq_zero {Z : B} {n m N : ℕ} (hn : n = 0) (h : n + m = N) (hm : m = N)
    {X : Fin n → B} (c : ∀ i, 𝟙_ B ⟶ Z ⊗ X i) (f : orderedTensor X ⟶ tensorPow Z m) :
    bendLower h c f = (eqToHom (unit_eq_orderedTensor hn X) ≫ f) ≫
      eqToHom (congrArg (tensorPow Z) hm) := by
  subst hn
  exact congrArg (· ≫ _) (Category.id_comp f).symm

/-- Equal numbers of strands have the same braids. -/
theorem exists_braidEquiv [BraidedCategory B] (Z : B) {m N : ℕ} (h : m = N) :
    ∃ e : BraidGroup m ≃ BraidGroup N, ∀ β,
      (∀ i, BraidGroup.toPerm N (e β) (Fin.cast h i) = Fin.cast h (BraidGroup.toPerm m β i)) ∧
      eqToHom (congrArg (tensorPow Z) h) ≫ (rep Z N (e β)).hom =
        (rep Z m β).hom ≫ eqToHom (congrArg (tensorPow Z) h) := by
  subst h
  exact ⟨Equiv.refl _, fun _ =>
    ⟨fun _ => rfl, (Category.id_comp _).trans (Category.comp_id _).symm⟩⟩

end Row

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {hd : IsEquator d left right back}

/-- The state of a point where no lines arrive, as a morphism from the unit. -/
def upperState (h₀ : (d.marks false).length = 0) (x : PointLabel hd) :
    𝟙_ (regionProduct E d.regions).carrier ⟶ orderedTensor fun i => (d.strand true i).obj :=
  eqToHom (unit_eq_orderedTensor h₀ _) ≫ x.hom

/-- Let only lines without walls leave a point and none arrive.  Its state is invariant exactly if
no braid that carries each line to a like one changes it. -/
theorem isInvariant_iff_upper (h₀ : (d.marks false).length = 0)
    (hline : ∀ i, ∃ x : {x : LineLabel P E // loopRegions x.region ⊆ d.regions},
      d.strand true i = .inl x ∧ x.1.size = 0) (x : PointLabel hd) :
    (∃ like, x.IsInvariant like) ↔ ∀ β : BraidGroup (d.marks true).length,
      (∀ i, d.strand true (BraidGroup.toPerm _ β i) = d.strand true i) →
        ∀ (Z : (regionProduct E d.regions).carrier)
          (z : ∀ X : StrandLabel P E d.regions, X.obj ⟶ Z),
          upperState h₀ x ≫ colourUpper (fun i => z (d.strand true i)) ≫ (rep Z _ β).hom =
            upperState h₀ x ≫ colourUpper fun i => z (d.strand true i) := by
  have hN : (d.marks true).length = size d.marks := by simp [size, h₀]
  have hplace (i : Fin (d.marks true).length) : place ⟨true, i⟩ = Fin.cast hN i :=
    Fin.ext (by simp [place, h₀])
  have hfalse {p : Prop} (i : Fin (d.marks false).length) : p := (Fin.cast h₀ i).elim0
  have key (Z : (regionProduct E d.regions).carrier) {β : BraidGroup (size d.marks)}
      {β' : BraidGroup (d.marks true).length}
      (hβ : eqToHom (congrArg (tensorPow Z) hN) ≫ (rep Z _ β).hom =
        (rep Z _ β').hom ≫ eqToHom (congrArg (tensorPow Z) hN))
      (c c' : ∀ i, 𝟙_ _ ⟶ Z ⊗ (d.strand false i).obj)
      (f : orderedTensor (fun i => (d.strand true i).obj) ⟶ tensorPow Z (d.marks true).length) :
      bendLower rfl c (x.hom ≫ f) ≫ (rep Z (size d.marks) β).hom = bendLower rfl c' (x.hom ≫ f) ↔
        upperState h₀ x ≫ f ≫ (rep Z _ β').hom = upperState h₀ x ≫ f := by
    rw [bendLower_of_eq_zero h₀ rfl hN, bendLower_of_eq_zero h₀ rfl hN, Category.assoc, hβ,
      ← Category.assoc, cancel_mono]
    simp only [upperState, Category.assoc]
  constructor
  · rintro ⟨like, hx⟩ β hβ Z z
    obtain ⟨e, he⟩ := exists_braidEquiv Z hN
    have hnil (i : Fin (d.marks true).length) : d.around true i = [] := by
      obtain ⟨y, hy, hy₀⟩ := hline i
      have h := (d.isPuncture true i).label_ends.length_eq
      rw [hy] at h
      exact List.eq_nil_of_length_eq_zero (h.trans (by simp [StrandLabel.walls, hy₀]))
    have := hx (e β) (Equiv.sigmaCongrRight fun
      | false => 1
      | true => BraidGroup.toPerm _ β) 0 ⟨?_, ?_⟩ (fun b i => .refl _) (fun b i => isTurn_zero _) Z
      (fun _ => 0) z
    · simp only [Iso.refl_hom, Category.id_comp] at this
      exact (key Z (he β).2 _ _ _).1 this
    · rintro ⟨_ | _, i⟩
      · exact hfalse i
      · exact ⟨rfl, hβ i, (hplace _).trans (((he β).1 i).symm.trans
          (congrArg _ (hplace i).symm))⟩
    · rintro ⟨_ | _, i⟩ q' m m' ⟨l, u, u', hu, -⟩
      · exact hfalse i
      · simp [hnil] at hu
  · intro h
    refine ⟨hasLikeWalls_of_isLeft fun b i => ?_, fun β π r hs ρ hρ Z c z => ?_⟩
    · cases b
      · exact hfalse i
      · obtain ⟨y, hy, -⟩ := hline i
        exact congrArg Sum.isLeft hy
    obtain ⟨e, he⟩ := exists_braidEquiv Z hN
    obtain ⟨β, rfl⟩ := e.surjective β
    have hρ' (i) : ρ true i = .refl _ := by
      obtain ⟨y, hy, hy₀⟩ := hline i
      exact (eq_refl_of_isTurn hy hy₀ (hρ true i)).1
    simp only [hρ', Iso.refl_hom, Category.id_comp]
    refine (key Z (he β).2 _ _ _).2 (h β (fun i => ?_) Z z)
    obtain ⟨hb, hl, hp⟩ := hs.1 ⟨true, i⟩
    generalize π ⟨true, i⟩ = q at hb hl hp
    obtain ⟨b, j⟩ := q
    obtain rfl : b = true := hb
    rw [hplace, hplace, (he β).1] at hp
    rw [← Fin.cast_injective _ hp]
    exact hl

end RefinedNotions.InvariantStates
