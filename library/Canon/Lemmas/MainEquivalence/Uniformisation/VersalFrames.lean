import Canon.Lemmas.MainEquivalence.Uniformisation.Versal

/-!
# Versal families of bundles with sections on the disc

A versal family of bundles, with a section on the disc over a covering of its base that is versal up
to a set of changes, is versal for bundles with sections on the disc up to these changes.

## Main results

* `ClassicalLanglands.Glueing.exists_hom_of_frame`: maps of bundles that respect the sections.
* `ClassicalLanglands.isVersal_ofTorsor`: versal families with sections.
-/

noncomputable section

universe u v w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor BeilinsonDrinfeldGrassmannian LanglandsStatement
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {Φ : J ⥤ CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} {C : DiscFamily Φ X} {H : Type u} [CommRing H]
  [HopfAlgebra k H]

/-- A map of bundles that respects the sections comes from one off the point. -/
theorem Glueing.exists_hom_of_frame {P Q : OffPoint (hopfGroup k H) C} (E : Glueing P)
    (F : Glueing Q) (f : P.algebra ⟶ Q.algebra)
    (t : MapOver (X ◁ (algSpec (.of k)).map (Φ.map f).op) F.torsor E.torsor)
    (h : F.frame ≫ t.hom = C.disc.map f.op ≫ E.frame) :
    ∃ m : P ⟶ Q, m.map = f ∧ m.torsor.hom ≫ E.off.hom = F.off.hom ≫ t.hom := by
  let T := E.off.lift (F.off.comp t) (C.off.map f.op) (C.offMap.naturality f.op)
  have hT : T.hom ≫ E.off.hom = F.off.hom ≫ t.hom := MapOver.lift_hom_fst _ _ _ _
  refine ⟨⟨f, T, E.off.isPullback.hom_ext ?_ ?_⟩, rfl, hT⟩
  · rw [Category.assoc, hT, reassoc_of% F.comm, h, Category.assoc, E.comm,
      reassoc_of% C.toDisc.naturality f.op]
  · rw [Category.assoc, T.isPullback.w, reassoc_of% Q.point_proj, Category.assoc, P.point_proj]
    exact (C.toOff.naturality f.op).symm

variable [Algebra.FiniteType k H] [QuasiCompact X.hom] {S : MorphismProperty J}
  {K : ∀ A : J, Set (C.disc.obj (op A) ⟶ hopfGroup k H)} {R W : J} (v : R ⟶ W)
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (Φ.obj R)))}
  {E' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (Φ.obj W)))}
  (e : MapOver (X ◁ (algSpec (.of k)).map (Φ.map v).op) E' E)
  {s : C.disc.obj (op W) ⟶ E'.tot} (hs : s ≫ E'.proj = C.discMap.app (op W))

theorem isVersal_ofTorsor
    (hE : ∀ ⦃A A₀ : J⦄ (f : A ⟶ A₀), S f →
      ∀ {N : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A)))}
        {N₀ : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (Φ.obj A₀)))}
        (q : MapOver (X ◁ (algSpec (.of k)).map (Φ.map f).op) N₀ N) (w₀ : R ⟶ A₀)
        (t₀ : MapOver (X ◁ (algSpec (.of k)).map (Φ.map w₀).op) N₀ E), ∃ (w : R ⟶ A)
          (t : MapOver (X ◁ (algSpec (.of k)).map (Φ.map w).op) N E), w ≫ f = w₀ ∧
            q.hom ≫ t.hom = t₀.hom)
    (hL : ∀ ⦃A A₀ : J⦄ (f : A ⟶ A₀), S f → ∀ (r : R ⟶ A) (w₀ : W ⟶ A₀), r ≫ f = v ≫ w₀ →
      ∀ τ : C.disc.obj (op A) ⟶ E.tot, τ ≫ E.proj = C.disc.map r.op ≫ C.discMap.app (op R) →
        C.disc.map f.op ≫ τ = C.disc.map w₀.op ≫ s ≫ e.hom → ∃ w : W ⟶ A, v ≫ w = r ∧
          w ≫ f = w₀ ∧ ∃ h ∈ K A, lift τ h ≫ E.act = C.disc.map w.op ≫ s ≫ e.hom) :
    (OffPoint.ofTorsor E' s hs).IsVersal S K := by
  intro Q Q₀ q hq n₀
  obtain ⟨F⟩ := Glueing.nonempty Q
  obtain ⟨F₀⟩ := Glueing.nonempty Q₀
  let M : Glueing (OffPoint.ofTorsor E' s hs) :=
    ⟨E', .ofPullback _ _, s, hs, OffPoint.framePoint_fst E' s hs⟩
  obtain ⟨T, hT, hT'⟩ := F.exists_mapOver F₀ q
  obtain ⟨U, hU, hU'⟩ := M.exists_mapOver F₀ n₀
  obtain ⟨r, t, hr, ht⟩ := hE q.map hq T (v ≫ n₀.map) (U.compOver e (by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, ← Functor.map_comp]))
  have ht : T.hom ≫ t.hom = U.hom ≫ e.hom := ht
  obtain ⟨w, hvw, hw, h, hh, hτ⟩ := hL q.map hq r n₀.map hr (F.frame ≫ t.hom) (by
      rw [Category.assoc, t.isPullback.w, reassoc_of% F.frame_proj]
      exact (C.discMap.naturality r.op).symm)
    (by rw [← reassoc_of% hT', ht, reassoc_of% hU'])
  let t' := e.lift t (X ◁ (algSpec (.of k)).map (Φ.map w).op) (by
    rw [← hvw, Functor.map_comp, op_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp])
  have ht' : t'.hom ≫ e.hom = t.hom := MapOver.lift_hom_fst _ _ _ _
  have hw' : n₀.map = w ≫ q.map := hw.symm
  have hf : (lift F.frame h ≫ F.torsor.act) ≫ t'.hom = C.disc.map w.op ≫ s := by
    refine e.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ht', lift_act_comp_hom, hτ, Category.assoc]
    · rw [Category.assoc, t'.isPullback.w, Category.assoc, reassoc_of% F.torsor.act_proj,
        lift_fst_assoc, reassoc_of% F.frame_proj, Category.assoc, hs]
      exact (C.discMap.naturality w.op).symm
  have hU'' : T.hom ≫ t'.hom = U.hom := by
    refine e.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ht', ht]
    · rw [Category.assoc, t'.isPullback.w, reassoc_of% T.isPullback.w, U.isPullback.w, hw',
        Functor.map_comp, op_comp, Functor.map_comp, MonoidalCategory.whiskerLeft_comp]
  obtain ⟨m, hm, hm'⟩ := M.exists_hom_of_frame (F.reframe h rfl) w t' hf
  have hm' : m.torsor.hom ≫ M.off.hom = F.off.hom ≫ t'.hom := hm'
  refine ⟨h, hh, m, by rw [hm, hw], M.off.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, hm', ← reassoc_of% hT, hU'', hU]
  · rw [Category.assoc, m.torsor.isPullback.w, reassoc_of% q.torsor.isPullback.w,
      n₀.torsor.isPullback.w, hw', hm, op_comp, Functor.map_comp]

end ClassicalLanglands

end
