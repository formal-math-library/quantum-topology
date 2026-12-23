import Canon.Lemmas.InfinityCat.CorepresentedFibreProductClasses

/-!
# Slices under a point and its image

A map `F` of the bases sends arrows out of a vertex to arrows out of its image.  So the slice under
the vertex maps to the slice under the image, and what lies under a further vertex corresponds.

## Main results

* `SatakeTheory.MainEquivalence.exists_comparison_maps`
* `SatakeTheory.MainEquivalence.isEquivalence_of_isStronglyInitial_base`: maps of left fibrations
  whose initial vertices lie over initial ones.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {B S O O₀ E : SSet.{u}}

/-- Two arrows that agree with a third one up to equalities. -/
theorem comp_eqToHom_eq_of_eq {C : Type*} [Category* C] {a b a' b' b₀ d : C} {x : a ⟶ b}
    {x' : a' ⟶ b'} {y : a' ⟶ d} {t : a ⟶ b₀} (ha : a = a') (hb : b = b') (hb₀ : b = b₀)
    (hd : d = b₀) (h : x ≫ eqToHom hb = eqToHom ha ≫ x') (h' : x ≫ eqToHom hb₀ = t)
    (ht : t = eqToHom ha ≫ y ≫ eqToHom hd) :
    x' ≫ eqToHom (hb.symm.trans (hb₀.trans hd.symm)) = y := by
  subst ha hb hb₀ hd
  simp_all

/-- **Lifts with a given class.** -/
theorem exists_lift_of_classes [Quasicategory B] {p : S ⟶ B} (hp : leftFibrations p) {q : O ⟶ B}
    (hq : leftFibrations q) {ι : O₀ ⟶ O} (hι : leftFibrations ι) {u : O₀ ⟶ S}
    (hu : ι ≫ q = u ≫ p) {v : E ⟶ S} {r : E ⟶ O} {w : E _⦋0⦌}
    (hw : IsStronglyInitial w) {z : O₀ _⦋0⦌} {o : O _⦋0⦌} (ε : hoObj o ⟶ hoObj (ι.app _ z))
    (α : hoObj o ⟶ hoObj (r.app _ w)) (β : hoObj (u.app _ z) ⟶ hoObj (v.app _ w))
    [IsIso (imageClass p β)] (h₀ : q.app _ (ι.app _ z) = p.app _ (u.app _ z))
    (h₁ : q.app _ (r.app _ w) = p.app _ (v.app _ w))
    (h : imageClass q ε ≫ eqToHom (congrArg hoObj h₀) ≫ imageClass p β =
      imageClass q α ≫ eqToHom (congrArg hoObj h₁)) :
    ∃ f : E ⟶ O₀, f ≫ ι = r ∧ ∃ j : Edge (u.app _ (f.app _ w)) (v.app _ w),
      p.app _ j.edge = B.σ 0 (p.app _ (u.app _ (f.app _ w))) := by
  have := hp.innerFibration
  have := hq.innerFibration
  have : Quasicategory S := quasicategory_of_innerFibration p
  have : Quasicategory O := quasicategory_of_innerFibration q
  have := hι.innerFibration
  have : Quasicategory O₀ := quasicategory_of_innerFibration ι
  obtain ⟨t, -, ht, -⟩ := exists_iso_lift hq ε α (eqToHom (congrArg hoObj h₀) ≫ imageClass p β ≫
    eqToHom (congrArg hoObj h₁.symm)) (by
      rw [reassoc_of% h, eqToHom_trans, eqToHom_refl, Category.comp_id])
  obtain ⟨b, hb, a, ha⟩ := exists_hom_lift hι z t
  obtain ⟨f, hf, rfl⟩ := hι.exists_map_of_isStronglyInitial r hw b hb
  refine ⟨f, hf, ?_⟩
  have h₂ : q.app _ (ι.app _ (f.app _ w)) = p.app _ (u.app _ (f.app _ w)) :=
    congrArg (fun g : O₀ ⟶ B => g.app _ (f.app _ w)) hu
  have h₃ : imageClass q (eqToHom (congrArg hoObj hb)) =
      eqToHom (congrArg (fun y => hoObj (q.app _ y)) hb) :=
    eqToHom_map (hoFunctor.map q).toFunctor _
  have h₄ : imageClass q (imageClass ι a) ≫ eqToHom (congrArg (fun y => hoObj (q.app _ y)) hb) =
      imageClass q t := by
    rw [← ha, imageClass_comp, h₃]
  rw [imageClass_imageClass] at h₄
  obtain ⟨j, hj, -⟩ := exists_edge_over hp
    (h₂.symm.trans ((congrArg (q.app _) hb).trans h₁)) (imageClass u a) β
    ((congrArg (· ≫ _) (imageClass_imageClass u p a)).trans (comp_eqToHom_eq_of_eq
      (congrArg hoObj h₀) (congrArg hoObj h₂) _ (congrArg hoObj h₁.symm) (imageClass_congr hu a) h₄
        ht))
  exact ⟨j, hj⟩

/-- A commutative square of arrows up to equalities. -/
theorem comp_eqToHom_eq_of_square {C : Type*} [Category* C] {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : C}
    {x : a₀ ⟶ a₁} {e : a₀ ⟶ a₂} {y : a₂ ⟶ a₃} {c : a₂ ⟶ a₄} {i : a₀ ⟶ a₅} {g : a₆ ⟶ a₀} [IsIso g]
    {r : a₅ ⟶ a₇} {l : a₆ ⟶ a₈} (h₁ : a₁ = a₂) (h₂ : a₃ = a₄) (h₃ : a₅ = a₆) (h₄ : a₇ = a₈)
    (h₅ : a₈ = a₄) (hx : x ≫ eqToHom h₁ = eqToHom rfl ≫ e)
    (hy : y ≫ eqToHom h₂ = eqToHom rfl ≫ c) (hi : i ≫ eqToHom h₃ = inv g)
    (hr : r ≫ eqToHom h₄ = eqToHom h₃ ≫ l) (h : g ≫ e ≫ c = l ≫ eqToHom h₅) :
    x ≫ eqToHom h₁ ≫ y = (i ≫ r) ≫ eqToHom (h₄.trans (h₅.trans h₂.symm)) := by
  subst h₁ h₂ h₃ h₄ h₅
  simp_all

/-- **Comparison of two slices** under points of the base and their images. -/
theorem exists_comparison_maps {B' T O' : SSet.{u}} [Quasicategory B] [Quasicategory B']
    {F : B' ⟶ B} {p : S ⟶ B} (hp : leftFibrations p) {q : O ⟶ B} (hq : leftFibrations q)
    {ι : O₀ ⟶ O} (hι : leftFibrations ι) {p' : O' ⟶ B'} (hp' : leftFibrations p') {t : T ⟶ B'}
    {u : O₀ ⟶ S} (hu : ι ≫ q = u ≫ p) {v : T ⟶ S} {w : T _⦋0⦌}
    (hw : IsStronglyInitial w) {o' : O' _⦋0⦌} (ho' : IsStronglyInitial o') {o : O _⦋0⦌}
    (ho : IsStronglyInitial o) {z : O₀ _⦋0⦌} {x σ : B _⦋0⦌} {x' τ : B' _⦋0⦌} (hx : q.app _ o = x)
    (hx' : p'.app _ o' = x') (hτ : t.app _ w = τ) (hσ : p.app _ (u.app _ z) = σ)
    (hσ' : q.app _ (ι.app _ z) = σ) (hτ' : p.app _ (v.app _ w) = F.app _ τ)
    {g : hoObj (F.app _ x') ⟶ hoObj x} [IsIso g] {a : hoObj x' ⟶ hoObj τ}
    {ε : hoObj o ⟶ hoObj (ι.app _ z)} {e : hoObj x ⟶ hoObj σ}
    (hε : imageClass q ε ≫ eqToHom (congrArg hoObj hσ') = eqToHom (congrArg hoObj hx) ≫ e)
    {β : hoObj (u.app _ z) ⟶ hoObj (v.app _ w)} {c : hoObj σ ⟶ hoObj (F.app _ τ)} [IsIso c]
    (hβ : imageClass p β ≫ eqToHom (congrArg hoObj hτ') = eqToHom (congrArg hoObj hσ) ≫ c)
    (h : g ≫ e ≫ c = imageClass F a) :
    ∃ (ι' : T ⟶ O') (r : O' ⟶ O) (f : T ⟶ O₀), ι' ≫ p' = t ∧ r ≫ q = p' ≫ F ∧ f ≫ ι = ι' ≫ r ∧
      IsStronglyInitial (r.app _ o') ∧ ∃ j : Edge (u.app _ (f.app _ w)) (v.app _ w),
        p.app _ j.edge = B.σ 0 (p.app _ (u.app _ (f.app _ w))) := by
  subst hx hx' hτ hσ
  have := hp'.innerFibration
  have : Quasicategory O' := quasicategory_of_innerFibration p'
  obtain ⟨y, hy, i, hyi, hi⟩ := exists_isStronglyInitial_of_isIso hq ho (inv g)
  obtain ⟨r, hr, rfl⟩ := hq.exists_map_of_isStronglyInitial (p' ≫ F) ho' y hy
  obtain ⟨b, hb, l, rfl⟩ := exists_hom_lift hp' o' a
  obtain ⟨ι', hι', rfl⟩ := hp'.exists_map_of_isStronglyInitial t hw b hb
  have : IsIso (imageClass p β) := by
    rw [(comp_eqToHom_iff _ _ _).1 hβ]
    infer_instance
  have h₁ : q.app _ (r.app _ (ι'.app _ w)) = F.app _ (p'.app _ (ι'.app _ w)) :=
    congrArg (fun f : O' ⟶ B => f.app _ (ι'.app _ w)) hr
  obtain ⟨f, hf, j, hj⟩ := exists_lift_of_classes hp hq hι hu (v := v) (r := ι' ≫ r) hw ε
    (i ≫ imageClass r l) β hσ' (h₁.trans ((congrArg (F.app _) hb).trans hτ'.symm)) (by
      refine (comp_eqToHom_eq_of_square (congrArg hoObj hσ') (congrArg hoObj hτ')
        (congrArg hoObj hy) (congrArg hoObj h₁) (congrArg (fun y => hoObj (F.app _ y)) hb) hε hβ hi
        (imageClass_congr hr l) ?_).trans ?_
      · exact h.trans ((imageClass_comp F _ _).trans (congrArg₂ (· ≫ ·)
          (imageClass_imageClass p' F l) (eqToHom_map (hoFunctor.map F).toFunctor _)))
      · exact congrArg (· ≫ _) ((congrArg (_ ≫ ·) (imageClass_imageClass r q l).symm).trans
          (imageClass_comp q _ _).symm))
  exact ⟨ι', r, f, hι', hr, hf, hyi, j, hj⟩

/-- An arrow over one between strongly initial vertices is an isomorphism. -/
theorem isIso_of_isStronglyInitial_base [Quasicategory B] [Quasicategory O] {q : O ⟶ B}
    (hq : leftFibrations q) {x y : O _⦋0⦌} (hx : IsStronglyInitial (q.app _ x))
    (hy : IsStronglyInitial (q.app _ y)) (a : hoObj x ⟶ hoObj y) : IsIso a := by
  obtain ⟨e, ⟨I⟩⟩ := hx.exists_invStruct hy
  have : IsIso (imageClass q a) := by
    rw [hx.hom_eq (imageClass q a) (edgeClass e)]
    exact (isInvertibleEdge_iff_isIso_class e).1 ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact isIso_of_isIso_imageClass hq a

/-- A map of left fibrations with strongly initial vertices over strongly initial ones is an
equivalence. -/
theorem isEquivalence_of_isStronglyInitial_base [Quasicategory B] {p : S ⟶ B} {q : O ⟶ B}
    (hp : leftFibrations p) (hq : leftFibrations q) {f : S ⟶ O} (h : f ≫ q = p) {w : S _⦋0⦌}
    {z : O _⦋0⦌} (hw : IsStronglyInitial w) (hz : IsStronglyInitial z)
    (hw' : IsStronglyInitial (p.app _ w)) (hz' : IsStronglyInitial (q.app _ z)) :
    InfinityCat.IsEquivalence f := by
  have := hq.innerFibration
  have : Quasicategory O := quasicategory_of_innerFibration q
  have h₁ : q.app _ (f.app _ w) = p.app _ w := congrArg (fun f : S ⟶ B => f.app _ w) h
  obtain ⟨e⟩ := hz.nonempty_edge (f.app _ w)
  obtain ⟨I⟩ := nonempty_invStruct_of_isIso_homMk e
    (isIso_of_isStronglyInitial_base hq hz' (h₁ ▸ hw') (edgeClass e))
  exact leftFibrations.isEquivalence_of_isStronglyInitial hp hq f h hw (hz.of_invStruct I)

end SatakeTheory.MainEquivalence
