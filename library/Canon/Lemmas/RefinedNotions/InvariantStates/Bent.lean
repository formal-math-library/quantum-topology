import Canon.Lemmas.DefectTQFT.RTDefect.UnlikeLines

/-!
# Invariant states with their arriving lines bent up

A line that arrives at a point is one that leaves it with the dual colour.  So a state of a point is
also a morphism from the unit: its lower row is bent up by coevaluations.  The condition that no
symmetry of the sphere around the point changes the state is read from this morphism.

## Main definitions and results

* `RefinedNotions.InvariantStates.bendUp`: a morphism between rows with its lower row bent up.
* `RefinedNotions.InvariantStates.isInvariant_iff_bent`: invariant states after bending.
* `RefinedNotions.InvariantStates.isInvariant_iff_ends`: the same for lines without walls, whose
  symmetries are braids.
-/

open CategoryTheory MonoidalCategory TensorCat BraidRep Braid DefectTQFT.RTDefect

noncomputable section

universe w v u

namespace RefinedNotions.InvariantStates

section Row

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] {Λ : Type w}

/-- Rows of equal length with equal objects have equal products. -/
theorem orderedTensor_congr {a b : ℕ} (h : a = b) {W : Fin a → B} {W' : Fin b → B}
    (hW : ∀ i, W i = W' (Fin.cast h i)) : orderedTensor W = orderedTensor W' := by
  subst h
  exact congrArg orderedTensor (funext hW)

/-- The ends of lines along the equator: first the arriving ones `s` from the right to the left, and
then the row `t`. -/
def endRow {n m : ℕ} (s : Fin n → Λ) (t : Fin m → Bool × Λ) : Fin (n + m) → Bool × Λ :=
  Fin.append (fun i => (false, s i.rev)) t

theorem endRow_zero {m : ℕ} (s : Fin 0 → Λ) (t : Fin m → Bool × Λ) (k : Fin m) :
    t k = endRow s t (Fin.cast (Nat.zero_add m).symm k) := by
  rw [endRow, ← Fin.append_right (fun i : Fin 0 => (false, s i.rev)) t k]
  congr 1
  ext
  simp

theorem endRow_succ {n m : ℕ} (s : Fin (n + 1) → Λ) (t : Fin m → Bool × Λ) (k : Fin (n + (m + 1))) :
    endRow (fun i => s i.succ) (Fin.cons (false, s 0) t) k =
      endRow s t (Fin.cast (by omega) k) := by
  induction k using Fin.addCases with
  | left i =>
    rw [endRow, endRow, Fin.append_left]
    have e : Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.castAdd (m + 1) i) =
        Fin.castAdd m i.castSucc := Fin.ext rfl
    rw [e, Fin.append_left, Fin.rev_castSucc]
  | right i =>
    rw [endRow, endRow, Fin.append_right]
    induction i using Fin.cases with
    | zero =>
      have e : Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.natAdd n 0) =
          Fin.castAdd m (Fin.last n) := Fin.ext rfl
      rw [e, Fin.append_left, Fin.rev_last, Fin.cons_zero]
    | succ i =>
      have e : Fin.cast (by omega : n + (m + 1) = n + 1 + m) (Fin.natAdd n i.succ) =
          Fin.natAdd (n + 1) i := Fin.ext (by simp; omega)
      rw [e, Fin.append_right, Fin.cons_succ]

variable [LeftRigidCategory B] (X : Λ → B)

/-- The colour of an end of a line with the object `X l`: an arriving line leaves with the dual
object. -/
abbrev endColour : Bool × Λ → B
  | (false, l) => ᘁ(X l)
  | (true, l) => X l

/-- A morphism between rows with its lower row bent up to the left by coevaluations, one end after
the other. -/
def bendUp : ∀ {n m : ℕ} (s : Fin n → Λ) (t : Fin m → Bool × Λ),
    (orderedTensor (fun i => X (s i)) ⟶ orderedTensor fun j => endColour X (t j)) →
      (𝟙_ B ⟶ orderedTensor fun k => endColour X (endRow s t k))
  | 0, m, s, t, f =>
    f ≫ eqToHom (orderedTensor_congr (Nat.zero_add m).symm fun k =>
      congrArg (endColour X) (endRow_zero s t k))
  | _ + 1, _, s, t, f =>
    bendUp (fun i => s i.succ) (Fin.cons (false, s 0) t)
      ((λ_ _).inv ≫ η_ (ᘁ(X (s 0)) : B) (X (s 0)) ▷ _ ≫ (α_ _ _ _).hom ≫ (ᘁ(X (s 0)) : B) ◁ f) ≫
        eqToHom (orderedTensor_congr (by omega) fun k =>
          congrArg (endColour X) (endRow_succ s t k))

variable {X}

theorem eqToHom_colourUpper {Z : B} (z : ∀ l, endColour X l ⟶ Z) {a b : ℕ} (h : a = b)
    {t : Fin a → Bool × Λ} {t' : Fin b → Bool × Λ} (ht : ∀ i, t i = t' (Fin.cast h i)) :
    eqToHom (orderedTensor_congr h fun i => congrArg (endColour X) (ht i)) ≫
        colourUpper (fun i => z (t' i)) =
      colourUpper (fun i => z (t i)) ≫ eqToHom (congrArg (tensorPow Z) h) := by
  subst h
  obtain rfl : t = t' := funext ht
  exact (Category.id_comp _).trans (Category.comp_id _).symm

omit [MonoidalCategory B] [LeftRigidCategory B] in
theorem comp_eqToHom_comp {A P P' Q Q' R : B} (f : A ⟶ P) {p : P = P'} {q : Q = Q'} {r : Q' = R}
    {g : P ⟶ Q} {g' : P' ⟶ Q'} (h : eqToHom p ≫ g' = g ≫ eqToHom q) :
    ((f ≫ eqToHom p) ≫ g') ≫ eqToHom r = (f ≫ g) ≫ eqToHom (q.trans r) := by
  subst p q r
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  rw [h]

omit [LeftRigidCategory B] in
theorem bend_comp_tensorHom {D Y W T Z S : B} (e : 𝟙_ B ⟶ D ⊗ Y) (z : D ⟶ Z) (f : Y ⊗ W ⟶ T)
    (g : T ⟶ S) :
    (λ_ W).inv ≫ (e ≫ z ▷ Y) ▷ W ≫ (α_ Z Y W).hom ≫ Z ◁ (f ≫ g) =
      ((λ_ W).inv ≫ e ▷ W ≫ (α_ D Y W).hom ≫ D ◁ f) ≫ (z ⊗ₘ g) := by
  simp only [comp_whiskerRight, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    associator_naturality_left_assoc, MonoidalCategory.tensorHom_def]
  rw [whisker_exchange_assoc]

/-- Bending the lower row after the ends are sent to copies of one object. -/
theorem bendLower_eq_bendUp {Z : B} (z : ∀ l, endColour X l ⟶ Z) : ∀ {n m N : ℕ} (h : n + m = N)
    (s : Fin n → Λ) (t : Fin m → Bool × Λ)
    (f : orderedTensor (fun i => X (s i)) ⟶ orderedTensor fun j => endColour X (t j)),
    bendLower h (fun i => η_ (ᘁ(X (s i)) : B) (X (s i)) ≫ z (false, s i) ▷ _)
        (f ≫ colourUpper fun j => z (t j)) =
      (bendUp X s t f ≫ colourUpper fun k => z (endRow s t k)) ≫
        eqToHom (congrArg (tensorPow Z) h)
  | 0, m, _, _, s, t, f =>
    (comp_eqToHom_comp f (eqToHom_colourUpper z (Nat.zero_add m).symm (endRow_zero s t))).symm
  | n + 1, m, N, h, s, t, f =>
    (congrArg (bendLower (n := n) (m := m + 1) (by omega : n + (m + 1) = N) fun i =>
      η_ (ᘁ(X (s i.succ)) : B) (X (s i.succ)) ≫ z (false, s i.succ) ▷ _)
        (bend_comp_tensorHom _ (z (false, s 0)) f (colourUpper fun j => z (t j)))).trans
      ((bendLower_eq_bendUp z (by omega : n + (m + 1) = N) (fun i => s i.succ)
        (Fin.cons (false, s 0) t) _).trans (comp_eqToHom_comp _ (eqToHom_colourUpper z
          (by omega : n + (m + 1) = n + 1 + m) (endRow_succ s t))).symm)

omit [LeftRigidCategory B] in
theorem comp_bend_comp {Z Y Y' W W' T : B} (c : 𝟙_ B ⟶ Z ⊗ Y) (g : Y ⟶ Y') (g' : W ⟶ W')
    (f : Y' ⊗ W' ⟶ T) :
    g' ≫ (λ_ W').inv ≫ (c ≫ Z ◁ g) ▷ W' ≫ (α_ Z Y' W').hom ≫ Z ◁ f =
      (λ_ W).inv ≫ c ▷ W ≫ (α_ Z Y W).hom ≫ Z ◁ ((g ⊗ₘ g') ≫ f) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
    associator_naturality_right_assoc, associator_naturality_middle_assoc,
    MonoidalCategory.tensorHom_def, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    MonoidalCategory.whiskerLeft_comp]

omit [LeftRigidCategory B] in
/-- Morphisms before the lower ends are bent. -/
theorem bendLower_comp {Z : B} : ∀ {n m N : ℕ} (h : n + m = N) {Y W : Fin n → B}
    (c : ∀ i, 𝟙_ B ⟶ Z ⊗ Y i) (g : ∀ i, Y i ⟶ W i) (f : orderedTensor W ⟶ tensorPow Z m),
    bendLower h (fun i => c i ≫ Z ◁ g i) f = bendLower h c (orderedTensorHom g ≫ f)
  | 0, _, _, _, _, _, _, _, f => congrArg (· ≫ _) (Category.id_comp f).symm
  | n + 1, m, N, h, Y, W, c, g, f =>
    (bendLower_comp (by omega : n + (m + 1) = N) (fun i => c i.succ) (fun i => g i.succ) _).trans
      (congrArg (bendLower (n := n) (m := m + 1) (by omega : n + (m + 1) = N) fun i => c i.succ)
        (comp_bend_comp (c 0) (g 0) (orderedTensorHom fun i => g i.succ) f))

/-- Every way to end an arriving line in `Z` comes from a morphism of the dual object. -/
theorem exists_coevaluation_comp {Z Y : B} (c : 𝟙_ B ⟶ Z ⊗ Y) :
    ∃ z : (ᘁY : B) ⟶ Z, η_ (ᘁY : B) Y ≫ z ▷ Y = c := by
  refine ⟨(λ_ _).inv ≫ (tensorRightHomEquiv (𝟙_ B) (ᘁY : B) Y Z).symm c, ?_⟩
  conv_rhs => rw [← (tensorRightHomEquiv (𝟙_ B) (ᘁY : B) Y Z).apply_symm_apply c]
  generalize (tensorRightHomEquiv (𝟙_ B) (ᘁY : B) Y Z).symm c = f
  simp [tensorRightHomEquiv, unitors_equal]

omit [LeftRigidCategory B] in
/-- Morphisms after the upper ends. -/
theorem orderedTensorHom_colourUpper {Z : B} : ∀ {n : ℕ} {Y W : Fin n → B} (g : ∀ i, Y i ⟶ W i)
    (z : ∀ i, W i ⟶ Z), orderedTensorHom g ≫ colourUpper z = colourUpper fun i => g i ≫ z i
  | 0, _, _, _, _ => Category.id_comp _
  | n + 1, Y, W, g, z => by
    change (g 0 ⊗ₘ orderedTensorHom fun i => g i.succ) ≫ (z 0 ⊗ₘ colourUpper fun i => z i.succ) =
      (g 0 ≫ z 0) ⊗ₘ colourUpper fun i => g i.succ ≫ z i.succ
    rw [tensorHom_comp_tensorHom, orderedTensorHom_colourUpper]

end Row

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Ends

variable (d : SphereDrawing P E)

/-- The ends of strands along the equator of a drawn sphere, with their directions. -/
def ends : Fin (size d.marks) → Bool × StrandLabel P E d.regions :=
  endRow (d.strand false) fun i => (true, d.strand true i)

theorem ends_place (q : Puncture d.marks) : ends d (place q) = (q.1, d.strand q.1 q.2) := by
  obtain ⟨_ | _, i⟩ := q
  · exact (Fin.append_left (fun i => (false, d.strand false i.rev))
      (fun i => (true, d.strand true i)) i.rev).trans
        (congrArg (fun i => (false, d.strand false i)) i.rev_rev)
  · exact Fin.append_right (fun i => (false, d.strand false i.rev))
      (fun i => (true, d.strand true i)) i

variable [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- A morphism from the lower to the upper row, with the lower row bent up. -/
def bentState (f : orderedTensor (fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    𝟙_ (regionProduct E d.regions).carrier ⟶
      orderedTensor fun k => endColour StrandLabel.obj (ends d k) :=
  bendUp StrandLabel.obj (d.strand false) (fun i => (true, d.strand true i)) f

end Ends

variable {d : SphereDrawing P E} {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ}
  {hd : IsEquator d left right back} [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- A state is invariant exactly if no symmetry of the sphere around its point changes the bent
state. -/
theorem isInvariant_iff_bent (x : PointLabel hd) (like : HasLikeWalls d.around d.sphere d.strand) :
    x.IsInvariant like ↔ ∀ β π r, IsSymmetry d.around back d.sphere d.strand β π r →
      ∀ ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj,
        (∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) →
          ∀ (Z : (regionProduct E d.regions).carrier)
            (z : ∀ l : Bool × StrandLabel P E d.regions, endColour StrandLabel.obj l ⟶ Z),
            bentState d (orderedTensorHom (fun i => (ρ false i).inv) ≫ x.hom ≫
                orderedTensorHom fun i => (ρ true i).hom) ≫
              colourUpper (fun k => z (ends d k)) ≫ (rep Z _ β).hom =
                bentState d x.hom ≫ colourUpper fun k => z (ends d k) := by
  have key {Z : (regionProduct E d.regions).carrier}
      (z : ∀ l : Bool × StrandLabel P E d.regions, endColour StrandLabel.obj l ⟶ Z)
      (ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj) :
      bendLower rfl (fun i => (η_ (ᘁ(d.strand false i).obj) (d.strand false i).obj ≫
          z (false, d.strand false i) ▷ _) ≫ Z ◁ (ρ false i).inv)
        (x.hom ≫ colourUpper fun i => (ρ true i).hom ≫ z (true, d.strand true i)) =
      bentState d (orderedTensorHom (fun i => (ρ false i).inv) ≫ x.hom ≫
        orderedTensorHom fun i => (ρ true i).hom) ≫ colourUpper fun k => z (ends d k) := by
    rw [bendLower_comp, ← orderedTensorHom_colourUpper]
    have e := bendLower_eq_bendUp z rfl (d.strand false) (fun i => (true, d.strand true i))
      (orderedTensorHom (fun i => (ρ false i).inv) ≫ x.hom ≫
        orderedTensorHom fun i => (ρ true i).hom)
    rw [eqToHom_refl, Category.comp_id, Category.assoc, Category.assoc] at e
    exact e
  have key' {Z : (regionProduct E d.regions).carrier}
      (z : ∀ l : Bool × StrandLabel P E d.regions, endColour StrandLabel.obj l ⟶ Z) :
      bendLower rfl (fun i => η_ (ᘁ(d.strand false i).obj) (d.strand false i).obj ≫
          z (false, d.strand false i) ▷ _)
        (x.hom ≫ colourUpper fun i => z (true, d.strand true i)) =
      bentState d x.hom ≫ colourUpper fun k => z (ends d k) := by
    have e := bendLower_eq_bendUp z rfl (d.strand false) (fun i => (true, d.strand true i)) x.hom
    rw [eqToHom_refl, Category.comp_id] at e
    exact e
  refine ⟨fun h β π r hs ρ hρ Z z => ?_, fun h β π r hs ρ hρ Z c z => ?_⟩
  · rw [← Category.assoc, ← key, ← key']
    exact h β π r hs ρ hρ Z (fun X => η_ (ᘁX.obj) X.obj ≫ z (false, X) ▷ _) fun X => z (true, X)
  · choose c' hc using fun X : StrandLabel P E d.regions => exists_coevaluation_comp (c X)
    let z' : ∀ l : Bool × StrandLabel P E d.regions, endColour StrandLabel.obj l ⟶ Z
      | (false, X) => c' X
      | (true, X) => z X
    have e := h β π r hs ρ hρ Z z'
    rw [← Category.assoc, ← key, ← key'] at e
    simp only [z', hc] at e
    exact e

/-- The places of the punctures on the equator are all different and fill it. -/
theorem bijective_place {marks : Bool → List ℕ} :
    Function.Bijective (place (marks := marks)) := by
  refine ⟨?_, fun k => ?_⟩
  · rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h
    · exact congrArg (Sigma.mk false) (Fin.rev_injective (Fin.castAdd_injective _ _ h))
    · have := congrArg Fin.val h
      simp only [place, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · have := congrArg Fin.val h
      simp only [place, Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · exact congrArg (Sigma.mk true) (Fin.natAdd_injective _ _ h)
  · induction k using Fin.addCases with
    | left i => exact ⟨⟨false, i.rev⟩, congrArg (Fin.castAdd _) i.rev_rev⟩
    | right i => exact ⟨⟨true, i⟩, rfl⟩

omit [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- The braid of a symmetry carries each end to a like one. -/
theorem ends_toPerm {β π r} (h : IsSymmetry d.around back d.sphere d.strand β π r)
    (k : Fin (size d.marks)) : ends d (BraidGroup.toPerm _ β k) = ends d k := by
  obtain ⟨q, rfl⟩ := bijective_place.surjective k
  obtain ⟨h₁, h₂, h₃⟩ := h.1 q
  rw [← h₃, ends_place, ends_place, h₂, h₁]

/-- Let only lines without walls meet at a point.  Its state is invariant exactly if no braid that
carries each end of a line to a like one changes the bent state. -/
theorem isInvariant_iff_ends
    (hline : ∀ b i, ∃ y : {x : LineLabel P E // loopRegions x.region ⊆ d.regions},
      d.strand b i = .inl y ∧ y.1.size = 0)
    (x : PointLabel hd) (like : HasLikeWalls d.around d.sphere d.strand) :
    x.IsInvariant like ↔ ∀ β : BraidGroup (size d.marks),
      (∀ k, ends d (BraidGroup.toPerm _ β k) = ends d k) →
        ∀ (Z : (regionProduct E d.regions).carrier)
          (z : ∀ l : Bool × StrandLabel P E d.regions, endColour StrandLabel.obj l ⟶ Z),
          bentState d x.hom ≫ colourUpper (fun k => z (ends d k)) ≫ (rep Z _ β).hom =
            bentState d x.hom ≫ colourUpper fun k => z (ends d k) := by
  rw [isInvariant_iff_bent]
  refine ⟨fun h β hβ Z z => ?_, fun h β π r hs ρ hρ Z z => ?_⟩
  · have hnil (b i) : d.around b i = [] := by
      obtain ⟨y, hy, hy₀⟩ := hline b i
      have h := (d.isPuncture b i).label_ends.length_eq
      rw [hy] at h
      exact List.eq_nil_of_length_eq_zero (h.trans (by simp [StrandLabel.walls, hy₀]))
    let e := _root_.Equiv.ofBijective _ (bijective_place (marks := d.marks))
    have hπ (q) : place (e.symm (BraidGroup.toPerm _ β (e q))) = BraidGroup.toPerm _ β (place q) :=
      e.apply_symm_apply _
    have := h β (e.trans ((BraidGroup.toPerm _ β).trans e.symm)) 0 ⟨fun q => ?_, ?_⟩
      (fun b i => .refl _) (fun b i => isTurn_zero _) Z z
    · simpa [FurtherTheory.RTDefect.orderedTensorHom_id] using this
    · have h := (ends_place d _).symm.trans ((congrArg (ends d) (hπ q)).trans
        ((hβ _).trans (ends_place d q)))
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h, hπ q⟩
    · rintro q q' m m' ⟨l, u, u', hu, -⟩
      simp [hnil] at hu
  · have hρ' (b i) : ρ b i = .refl _ := by
      obtain ⟨y, hy, hy₀⟩ := hline b i
      exact (eq_refl_of_isTurn hy hy₀ (hρ b i)).1
    simpa [hρ', FurtherTheory.RTDefect.orderedTensorHom_id] using h β (ends_toPerm hs) Z z

end RefinedNotions.InvariantStates
