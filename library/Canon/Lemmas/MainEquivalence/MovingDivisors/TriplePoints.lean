import Canon.Lemmas.MainEquivalence.MovingDivisors.TripleFrames
import Canon.Lemmas.MainEquivalence.Push.PartPoints

/-!
# Points of the torsor of triples

A point of the torsor of triples is a point of a bundle `E`, one of a bundle `F` and a frame of a
line, over one point of the base.  Where the section of the line is invertible these points have a
position.

## Main results

* `MainEquivalence.exists_triple`, `MainEquivalence.triple_hom_ext`: points are triples.
* `MainEquivalence.act_tripleFst`, `MainEquivalence.act_tripleSnd`,
  `MainEquivalence.act_tripleLine`: the action of the groups.
* `MainEquivalence.exists_triple_units`, `MainEquivalence.exists_triple_part`: points over the part
  where the section is invertible.
* `MainEquivalence.exists_triple_position`: their positions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section TripleProducts

variable {B : Scheme.{u}} {G P L Y Z Z₀ : Over B} [GrpObj G] [GrpObj P] [GrpObj L]
  {E : SchemeTorsor G Y} {F : SchemeTorsor P Z₀} {ℓ : SchemeTorsor L Z} {q : Y ⟶ Z} {r : Z ⟶ Z₀}

/-- A torsor with maps to `E`, `F` and `ℓ` **is a torsor of triples**: its points are the triples
over one point of the base, and the groups act on their components. -/
structure IsTriples (E : SchemeTorsor G Y) (F : SchemeTorsor P Z₀) (ℓ : SchemeTorsor L Z)
    (q : Y ⟶ Z) (r : Z ⟶ Z₀) (T : SchemeTorsor (G ⊗ (P ⊗ L)) Y) (x : T.tot ⟶ E.tot)
    (y : T.tot ⟶ F.tot) (l : T.tot ⟶ ℓ.tot) : Prop where
  fst_proj : x ≫ E.proj = T.proj
  snd_proj : y ≫ F.proj = T.proj ≫ q ≫ r
  line_proj : l ≫ ℓ.proj = T.proj ≫ q
  exists_lift {W : Over B} {a : W ⟶ E.tot} {b : W ⟶ F.tot} {c : W ⟶ ℓ.tot}
    (hb : b ≫ F.proj = a ≫ E.proj ≫ q ≫ r) (hc : c ≫ ℓ.proj = a ≫ E.proj ≫ q) :
    ∃ t : W ⟶ T.tot, t ≫ x = a ∧ t ≫ y = b ∧ t ≫ l = c
  hom_ext {W : Over B} {t t' : W ⟶ T.tot} (hx : t ≫ x = t' ≫ x) (hy : t ≫ y = t' ≫ y)
    (hl : t ≫ l = t' ≫ l) : t = t'
  act_fst {W : Over B} (t : W ⟶ T.tot) (a : W ⟶ G ⊗ (P ⊗ L)) :
    (lift t a ≫ T.act) ≫ x = lift (t ≫ x) (a ≫ fst _ _) ≫ E.act
  act_snd {W : Over B} (t : W ⟶ T.tot) (a : W ⟶ G ⊗ (P ⊗ L)) :
    (lift t a ≫ T.act) ≫ y = lift (t ≫ y) (a ≫ snd _ _ ≫ fst _ _) ≫ F.act
  act_line {W : Over B} (t : W ⟶ T.tot) (a : W ⟶ G ⊗ (P ⊗ L)) :
    (lift t a ≫ T.act) ≫ l = lift (t ≫ l) (a ≫ snd _ _ ≫ snd _ _) ≫ ℓ.act

/-- The product of a torsor with inverse images of two others is a torsor of triples. -/
theorem isTriples_prod : IsTriples E F ℓ q r
    (E.prod (((F.pullback r).prod ℓ).pullback q)) (E.prodFst _)
    (E.prodSnd _ ≫ SchemeTorsor.pullbackFst _ _ ≫ SchemeTorsor.prodFst _ _ ≫ F.pullbackFst _)
    (E.prodSnd _ ≫ SchemeTorsor.pullbackFst _ _ ≫ SchemeTorsor.prodSnd _ _) where
  fst_proj := rfl
  snd_proj := by
    rw [SchemeTorsor.prod_proj, (E.isPullback_prodFst _).w]
    simp only [Category.assoc]
    rw [F.pullbackFst_proj, ← SchemeTorsor.pullbackFst_proj_assoc, SchemeTorsor.prod_proj,
      Category.assoc]
  line_proj := by
    rw [SchemeTorsor.prod_proj, (E.isPullback_prodFst _).w, Category.assoc, Category.assoc,
      Category.assoc, ← SchemeTorsor.pullbackFst_proj, SchemeTorsor.prod_proj,
      ((F.pullback r).isPullback_prodFst ℓ).w]
  exists_lift {W a b c} hb hc := by
    have h₁ : b ≫ F.proj = (c ≫ ℓ.proj) ≫ r := by rw [hb, hc, Category.assoc, Category.assoc]
    let y' := (F.isPullback_pullbackFst r).lift b _ h₁
    have hy' : y' ≫ (F.pullback r).proj = c ≫ ℓ.proj := IsPullback.lift_snd ..
    let z := ((F.pullback r).isPullback_prodFst ℓ).lift y' c hy'
    have hz₁ : z ≫ (F.pullback r).prodFst ℓ = y' := IsPullback.lift_fst ..
    have hz₂ : z ≫ (F.pullback r).prodSnd ℓ = c := IsPullback.lift_snd ..
    have hz : z ≫ ((F.pullback r).prod ℓ).proj = (a ≫ E.proj) ≫ q := by
      rw [SchemeTorsor.prod_proj, reassoc_of% hz₁, hy', hc, Category.assoc]
    let z' := (((F.pullback r).prod ℓ).isPullback_pullbackFst q).lift z _ hz
    have hz' : z' ≫ ((F.pullback r).prod ℓ).pullbackFst q = z := IsPullback.lift_fst ..
    have h₂ : a ≫ E.proj = z' ≫ (((F.pullback r).prod ℓ).pullback q).proj :=
      (IsPullback.lift_snd ..).symm
    refine ⟨(E.isPullback_prodFst _).lift a z' h₂, IsPullback.lift_fst .., ?_, ?_⟩
    · refine ((E.isPullback_prodFst _).lift_snd_assoc _ _ h₂ _).trans ?_
      rw [reassoc_of% hz', reassoc_of% hz₁]
      exact IsPullback.lift_fst ..
    · refine ((E.isPullback_prodFst _).lift_snd_assoc _ _ h₂ _).trans ?_
      rw [reassoc_of% hz', hz₂]
  hom_ext {W t t'} h₁ h₂ h₃ := by
    refine (E.isPullback_prodFst _).hom_ext h₁
      ((((F.pullback r).prod ℓ).isPullback_pullbackFst q).hom_ext
        (((F.pullback r).isPullback_prodFst ℓ).hom_ext ((F.isPullback_pullbackFst r).hom_ext ?_ ?_)
          ?_) ?_)
    · simpa only [Category.assoc] using h₂
    · have h := h₃ =≫ ℓ.proj
      simp only [Category.assoc] at h ⊢
      rwa [((F.pullback r).isPullback_prodFst ℓ).w]
    · simpa only [Category.assoc] using h₃
    · have h := h₁ =≫ E.proj
      simp only [Category.assoc] at h ⊢
      rwa [← (E.isPullback_prodFst (((F.pullback r).prod ℓ).pullback q)).w]
  act_fst t a := by
    rw [Category.assoc, E.act_prodFst, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  act_snd t a := by
    simp only [E.act_prodSnd_assoc, SchemeTorsor.act_pullbackFst_assoc,
      SchemeTorsor.act_prodFst_assoc, F.act_pullbackFst, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc, lift_snd, Category.assoc]
  act_line t a := by
    simp only [E.act_prodSnd_assoc, SchemeTorsor.act_pullbackFst_assoc, SchemeTorsor.act_prodSnd,
      comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]

theorem isTriples_torsorTriples : IsTriples E F ℓ q r (torsorTriples F ℓ r q E) (E.prodFst _)
    (torsorTriplesSnd F ℓ r q E) (torsorTriplesThd F ℓ r q E) :=
  isTriples_prod

end TripleProducts

variable {k : Type u} [CommRing k] {X P G : Over (Spec (CommRingCat.of k))} [GrpObj P] [GrpObj G]
  {A₀ S A : CommAlgCat.{u} k} {F : SchemeTorsor P (X ⊗ (algSpec (.of k)).obj (op A₀))}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {g : A₀ ⟶ S}
  {f : S ⟶ A} {E : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))}
  {W : Over (Spec (CommRingCat.of k))}

theorem isTriples_tripleFrames : IsTriples E F ℓ (X ◁ (algSpec (.of k)).map f.op)
    (X ◁ (algSpec (.of k)).map g.op) (tripleFrames F ℓ g f E) (tripleFst F ℓ g f E)
      (tripleSnd F ℓ g f E) (tripleLine F ℓ g f E) :=
  isTriples_torsorTriples

@[reassoc]
theorem tripleFst_proj : tripleFst F ℓ g f E ≫ E.proj = (tripleFrames F ℓ g f E).proj :=
  isTriples_tripleFrames.fst_proj

theorem tripleLine_proj : tripleLine F ℓ g f E ≫ ℓ.proj =
    (tripleFrames F ℓ g f E).proj ≫ X ◁ (algSpec (.of k)).map f.op :=
  isTriples_tripleFrames.line_proj

theorem tripleSnd_proj : tripleSnd F ℓ g f E ≫ F.proj =
    (tripleFrames F ℓ g f E).proj ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op := by
  rw [← whiskerLeft_algSpec_comp]
  exact isTriples_tripleFrames.snd_proj

/-- **Points of the torsor of triples.** -/
theorem exists_triple {x : W ⟶ E.tot} {y : W ⟶ F.tot} {l : W ⟶ ℓ.tot}
    (hy : y ≫ F.proj = x ≫ E.proj ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op)
    (hl : l ≫ ℓ.proj = x ≫ E.proj ≫ X ◁ (algSpec (.of k)).map f.op) :
    ∃ t : W ⟶ (tripleFrames F ℓ g f E).tot, t ≫ tripleFst F ℓ g f E = x ∧
      t ≫ tripleSnd F ℓ g f E = y ∧ t ≫ tripleLine F ℓ g f E = l := by
  rw [← whiskerLeft_algSpec_comp] at hy
  exact isTriples_tripleFrames.exists_lift hy hl

/-- Points of the torsor of triples are determined by their three components. -/
theorem triple_hom_ext {t t' : W ⟶ (tripleFrames F ℓ g f E).tot}
    (h₁ : t ≫ tripleFst F ℓ g f E = t' ≫ tripleFst F ℓ g f E)
    (h₂ : t ≫ tripleSnd F ℓ g f E = t' ≫ tripleSnd F ℓ g f E)
    (h₃ : t ≫ tripleLine F ℓ g f E = t' ≫ tripleLine F ℓ g f E) : t = t' :=
  isTriples_tripleFrames.hom_ext h₁ h₂ h₃

/-- The action on the point of `E`. -/
theorem act_tripleFst (t : W ⟶ (tripleFrames F ℓ g f E).tot) (a : W ⟶ G ⊗ (P ⊗ lineUnits k)) :
    (lift t a ≫ (tripleFrames F ℓ g f E).act) ≫ tripleFst F ℓ g f E =
      lift (t ≫ tripleFst F ℓ g f E) (a ≫ fst _ _) ≫ E.act :=
  isTriples_tripleFrames.act_fst t a

/-- The action on the point of `F`. -/
theorem act_tripleSnd (t : W ⟶ (tripleFrames F ℓ g f E).tot) (a : W ⟶ G ⊗ (P ⊗ lineUnits k)) :
    (lift t a ≫ (tripleFrames F ℓ g f E).act) ≫ tripleSnd F ℓ g f E =
      lift (t ≫ tripleSnd F ℓ g f E) (a ≫ snd _ _ ≫ fst _ _) ≫ F.act :=
  isTriples_tripleFrames.act_snd t a

/-- The action on the frame of the line. -/
theorem act_tripleLine (t : W ⟶ (tripleFrames F ℓ g f E).tot) (a : W ⟶ G ⊗ (P ⊗ lineUnits k)) :
    (lift t a ≫ (tripleFrames F ℓ g f E).act) ≫ tripleLine F ℓ g f E =
      lift (t ≫ tripleLine F ℓ g f E) (a ≫ snd _ _ ≫ snd _ _) ≫ ℓ.act :=
  isTriples_tripleFrames.act_line t a

variable {s : SectionOfLine ℓ} {t : W ⟶ (tripleFrames F ℓ g f E).tot}

/-- The section is invertible at the triples over the part where it has no zeros. -/
theorem exists_triple_units {a : W ⟶ familyPullback s.partToBase f}
    (ha : a ≫ s.partMap f = t ≫ (tripleFrames F ℓ g f E).proj) :
    ∃ u, t ≫ tripleLine F ℓ g f E ≫ s.toFun = u ≫ lineUnitsInclusion k := by
  let e := MapOver.ofPullback ℓ (X ◁ (algSpec (.of k)).map f.op)
  obtain ⟨u, hu⟩ := SectionOfLine.exists_units_partMap e (s' := s.pullback _) rfl
  have h : (t ≫ tripleLine F ℓ g f E) ≫ ℓ.proj = (a ≫ s.partMap f) ≫
      X ◁ (algSpec (.of k)).map f.op := by
    rw [ha, Category.assoc, Category.assoc, tripleLine_proj]
  let l := (ℓ.isPullback_pullbackFst _).lift _ _ h
  have hl : l ≫ (ℓ.pullback _).proj = a ≫ s.partMap f := IsPullback.lift_snd ..
  refine ⟨((ℓ.pullback _).isPullback_pullbackFst (s.partMap f)).lift l a hl ≫ u, ?_⟩
  rw [Category.assoc, ← hu, IsPullback.lift_fst_assoc]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ s.toFun) (IsPullback.lift_fst _ _ _ h).symm)).trans (Category.assoc _ _ _)

/-- The triples at which the section is invertible lie over the part where it has no zeros. -/
theorem exists_triple_part {u : W ⟶ lineUnits k}
    (hu : t ≫ tripleLine F ℓ g f E ≫ s.toFun = u ≫ lineUnitsInclusion k) :
    ∃ a : W ⟶ familyPullback s.partToBase f,
      a ≫ s.partMap f = t ≫ (tripleFrames F ℓ g f E).proj := by
  let e := MapOver.ofPullback ℓ (X ◁ (algSpec (.of k)).map f.op)
  have h : (t ≫ tripleLine F ℓ g f E) ≫ ℓ.proj = (t ≫ (tripleFrames F ℓ g f E).proj) ≫
      X ◁ (algSpec (.of k)).map f.op := by
    rw [Category.assoc, Category.assoc, tripleLine_proj]
  obtain ⟨a, ha⟩ := SectionOfLine.exists_partMap_eq e (s' := s.pullback _) rfl
    (l := (ℓ.isPullback_pullbackFst _).lift _ _ h) (u := u) (by
      rw [← hu]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ s.toFun) (IsPullback.lift_fst _ _ _ h))).trans (Category.assoc _ _ _))
  exact ⟨a, ha.trans (IsPullback.lift_snd _ _ _ h)⟩

variable {j : P ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom]
  (θ : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op) (E.pullback (s.partMap f))
    (inducedAlong j F))

/-- **Triples over the part where the section has no zeros have a position.** -/
theorem exists_triple_position {a : W ⟶ familyPullback s.partToBase f}
    (ha : a ≫ s.partMap f = t ≫ (tripleFrames F ℓ g f E).proj) :
    ∃ δ, IsFramePosition θ (t ≫ tripleFst F ℓ g f E) (t ≫ tripleSnd F ℓ g f E) δ :=
  exists_isFramePosition θ (a := a) (by rw [Category.assoc, tripleFst_proj, ha])
    (by rw [Category.assoc, Category.assoc, tripleSnd_proj, tripleFst_proj_assoc])

end MainEquivalence
