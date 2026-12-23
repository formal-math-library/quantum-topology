import Canon.Lemmas.MainEquivalence.Uniformisation.Versal

/-!
# Maps of glued bundles to bundles that agree on a part of their bases

Let two torsors `E` and `F` agree on a part `O` of their bases, and let a bundle be glued from a
torsor off a point and a section on the disc.  A map of this bundle to `E` that factors through `O`
off the point gives a map to `F` of the bundle changed by a loop, if the loop moves the section on
the disc to one of `F`.

## Main definition

* `ClassicalLanglands.Glueing.AgreeOff`: maps to `E` and `F` that agree off the point.

## Main results

* `ClassicalLanglands.Glueing.exists_mapOver_of_off`: maps of a glued bundle.
* `ClassicalLanglands.Glueing.exists_agreeOff`: maps of the bundle changed by a loop.
* `ClassicalLanglands.Glueing.AgreeOff.hom_comp`: they are natural.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor LanglandsStatement
open scoped MonObj

namespace ClassicalLanglands.Glueing

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} {C : DiscFamily Φ X} {H : Type u} [CommRing H]
  [HopfAlgebra k H] {R R₀ : OffPoint (hopfGroup k H) C} {Y Y' O : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor (hopfGroup k H) Y} {F : SchemeTorsor (hopfGroup k H) Y'}
  {N : SchemeTorsor (hopfGroup k H) O} {o : O ⟶ Y} {o' : O ⟶ Y'} (L : MapOver o N E)
  (K : MapOver o' N F) {b : X ⊗ (algSpec (.of k)).obj (op (Φ.obj R.algebra)) ⟶ Y}
  {b' : X ⊗ (algSpec (.of k)).obj (op (Φ.obj R.algebra)) ⟶ Y'}
  {l : C.meet.obj (op R.algebra) ⟶ hopfGroup k H}

/-- Let the torsors `E` and `F` agree on a part of their bases. A map of a bundle to `E` and one of
the bundle changed by a loop to `F` *agree off the point* if there they are the same map to this
part. -/
def AgreeOff (G : Glueing R) (G' : Glueing (R.move l)) (m : MapOver b G.torsor E)
    (m' : MapOver b' G'.torsor F) : Prop :=
  ∃ (w : C.off.obj (op R.algebra) ⟶ O) (T : MapOver w R.torsor N),
    T.hom ≫ L.hom = G.off.hom ≫ m.hom ∧ T.hom ≫ K.hom = G'.off.hom ≫ m'.hom

variable [Algebra.FiniteType k H]

/-- **Maps of a glued bundle to another torsor** are given by one off the point and a section on the
disc. -/
theorem exists_mapOver_of_off (G : Glueing R)
    (T : MapOver (C.offMap.app (op R.algebra) ≫ b) R.torsor E)
    {s : C.disc.obj (op R.algebra) ⟶ E.tot} (hs : s ≫ E.proj = C.discMap.app (op R.algebra) ≫ b)
    (h : R.point ≫ T.hom = C.toDisc.app (op R.algebra) ≫ s) :
    ∃ m : MapOver b G.torsor E, G.off.hom ≫ m.hom = T.hom :=
  let ⟨m, hm, _⟩ := (C.hasGlueCharts (op R.algebra)).exists_mapOver (C.isPullback _)
    (R.torsor.ofPoint R.point R.point_proj) (meetToDisc _ C _) G.off
    (G.torsor.ofPoint G.frame G.frame_proj) (comm_ofPoint R.point_proj G.off G.frame_proj G.comm)
    (f := b) rfl rfl T (E.ofPoint s hs) (comm_ofPoint R.point_proj T hs h)
  ⟨m, hm⟩

variable {L K} [Mono o']

/-- **Maps of bundles changed by loops.** If a loop moves the section on the disc to one of `F`,
then the bundle that it makes maps to `F`. Here the disc may be changed by an automorphism. -/
theorem exists_agreeOff {G : Glueing R} {m : MapOver b G.torsor E}
    {w : C.off.obj (op R.algebra) ⟶ O} (hw : w ≫ o = C.offMap.app (op R.algebra) ≫ b)
    (hw' : w ≫ o' = C.offMap.app (op R.algebra) ≫ b')
    {D M : Over (Spec (CommRingCat.of k))} {i : M ⟶ D} {d : D ⟶ C.disc.obj (op R.algebra)} [IsIso d]
    {p : M ⟶ C.meet.obj (op R.algebra)} [Epi p] (hp : p ≫ C.toDisc.app (op R.algebra) = i ≫ d)
    {z : M ⟶ N.tot} (hz : z ≫ L.hom = i ≫ d ≫ G.frame ≫ m.hom) {r : D ⟶ F.tot}
    (hr : r ≫ F.proj = d ≫ C.discMap.app (op R.algebra) ≫ b')
    (hz' : lift (z ≫ K.hom) (p ≫ l) ≫ F.act = i ≫ r) (G' : Glueing (R.move l)) :
    ∃ m' : MapOver b' G'.torsor F, AgreeOff L K G G' m m' := by
  let T := L.lift (G.off.comp m) w hw
  have hT : T.hom ≫ L.hom = G.off.hom ≫ m.hom := MapOver.lift_hom_fst _ _ _ _
  have h₁ : p ≫ R.point ≫ T.hom = z := by
    refine L.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hT, reassoc_of% G.comm, reassoc_of% hp, hz]
    · have h₂ := congrArg (· ≫ F.proj) hz'
      simp only [Category.assoc, F.act_proj, lift_fst_assoc, K.isPullback.w, hr] at h₂
      rw [← cancel_mono o', Category.assoc, Category.assoc, Category.assoc, Category.assoc, h₂,
        reassoc_of% T.isPullback.w, reassoc_of% R.point_proj, hw', reassoc_of% (C.isPullback _).w,
        reassoc_of% hp]
  obtain ⟨m', hm'⟩ := exists_mapOver_of_off G' (T.compOver K hw') (s := inv d ≫ r)
    (by rw [Category.assoc, hr, IsIso.inv_hom_id_assoc]) (by
      rw [← cancel_epi p]
      show p ≫ (lift R.point l ≫ R.torsor.act) ≫ T.hom ≫ K.hom = p ≫ C.toDisc.app _ ≫ inv d ≫ r
      rw [reassoc_of% hp, IsIso.hom_inv_id_assoc, ← hz', ← h₁, ← Category.assoc _ T.hom,
        lift_act_comp_hom T R.point l, lift_act_comp_hom K, comp_lift_assoc]
      simp only [Category.assoc])
  exact ⟨m', w, T, hT, hm'.symm⟩

/-- **They are natural** in the glued bundle. -/
theorem AgreeOff.hom_comp {G : Glueing R} {G' : Glueing (R.move l)} {m : MapOver b G.torsor E}
    {m' : MapOver b' G'.torsor F} (h : AgreeOff L K G G' m m')
    {l₀ : C.meet.obj (op R₀.algebra) ⟶ hopfGroup k H} {G₀ : Glueing R₀} {G₀' : Glueing (R₀.move l₀)}
    {b₀ : X ⊗ (algSpec (.of k)).obj (op (Φ.obj R₀.algebra)) ⟶ Y}
    {b₀' : X ⊗ (algSpec (.of k)).obj (op (Φ.obj R₀.algebra)) ⟶ Y'} {m₀ : MapOver b₀ G₀.torsor E}
    {m₀' : MapOver b₀' G₀'.torsor F} (h₀ : AgreeOff L K G₀ G₀' m₀ m₀') {j : R ⟶ R₀}
    (hj : (G.hom G₀ j).torsor.hom ≫ m.hom = m₀.hom) (hl : C.meet.map j.map.op ≫ l = l₀)
    (hb : X ◁ (algSpec (.of k)).map (Φ.map j.map).op ≫ b' = b₀') :
    (G'.hom G₀' (OffPoint.moveHom j hl)).torsor.hom ≫ m'.hom = m₀'.hom := by
  obtain ⟨w, T, hT, hT'⟩ := h
  obtain ⟨w₀, T₀, hT₀, hT₀'⟩ := h₀
  have h₁ : j.torsor.hom ≫ T.hom = T₀.hom := by
    refine L.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, hT, ← reassoc_of% G.off_hom G₀ j, hj, hT₀]
    · rw [← cancel_mono o', Category.assoc, Category.assoc, Category.assoc, ← K.isPullback.w,
        reassoc_of% hT', reassoc_of% hT₀', m'.isPullback.w, m₀'.isPullback.w,
        reassoc_of% G'.off.isPullback.w, reassoc_of% G₀'.off.isPullback.w,
        reassoc_of% j.torsor.isPullback.w, ← hb]
      exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ b') (C.offMap.naturality j.map.op)).trans (Category.assoc _ _ _)))
  subst hb
  refine congrArg MapOver.hom (LanglandsSpectral.mapOver_eq_of_hasGlueCharts
    (C.hasGlueCharts (op R₀.algebra)) (m := (G'.hom G₀' (OffPoint.moveHom j hl)).torsor.comp m')
      (m' := m₀') G₀'.off ?_)
  have h₂ : G₀'.off.hom ≫ (G'.hom G₀' (OffPoint.moveHom j hl)).torsor.hom =
    j.torsor.hom ≫ G'.off.hom := G'.off_hom G₀' _
  show G₀'.off.hom ≫ (G'.hom G₀' (OffPoint.moveHom j hl)).torsor.hom ≫ m'.hom = _
  rw [reassoc_of% h₂, ← hT', reassoc_of% h₁, hT₀']

end ClassicalLanglands.Glueing

end
