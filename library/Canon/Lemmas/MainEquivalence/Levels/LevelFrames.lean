import Canon.Lemmas.MainEquivalence.Levels.LevelSections
import Canon.Lemmas.MainEquivalence.Levels.VersalGlueings
import Canon.Lemmas.MainEquivalence.Uniformisation.VersalFrames

/-!
# Versal families of bundles with sections of high level

A versal family of bundles has, smooth locally on its base, a section on the disc at a rational
point that is versal up to arcs that are the unit to a given order.  Every bundle with a section on
the disc that comes from the first family comes from the second one up to such an arc.

## Main results

* `ClassicalLanglands.exists_levelSection_along`
* `ClassicalLanglands.exists_isVersal_glueing`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory MonoidalCategory AlgebraicGeometry Opposite
open LanglandsStatement DerivedGeometry AlgebraicGeometry.SchemeTorsor
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- Versal sections on the disc of a torsor on a scheme to which the disc maps. -/
theorem exists_levelSection_along {R : CommAlgCat.{u} k} {Y : Over (Spec (CommRingCat.of k))}
    (E : SchemeTorsor (hopfGroup k H) Y) (d : discOver k R ⟶ Y) {m : ℕ} (hm : m ≠ 0) :
    ∃ (W : CommAlgCat.{u} k) (v : R ⟶ W) (s : discOver k W ⟶ E.tot),
      v.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap v.hom.toRingHom) ∧
      s ≫ E.proj = discOverMap v ≫ d ∧ ∀ ⦃A A₀ : CommAlgCat.{u} k⦄ (p : A ⟶ A₀),
        Function.Surjective p.hom → ∀ (r : R ⟶ A) (w₀ : W ⟶ A₀), r ≫ p = v ≫ w₀ →
          ∀ τ : discOver k A ⟶ E.tot, τ ≫ E.proj = discOverMap r ≫ d →
            discOverMap p ≫ τ = discOverMap w₀ ≫ s → ∃ w : W ⟶ A, v ≫ w = r ∧ w ≫ p = w₀ ∧
              ∃ h ∈ levelArcs (hopfGroup k H) m A, lift τ h ≫ E.act = discOverMap w ≫ s := by
  obtain ⟨W, v, s, hv, hv', hs, key⟩ := exists_levelSection (E.pullback d) hm
  have hE := E.isPullback_pullbackFst d
  refine ⟨W, v, s ≫ E.pullbackFst d, hv, hv', by rw [Category.assoc, E.pullbackFst_proj,
    reassoc_of% hs], fun A A₀ p hp r w₀ hr τ hτ hτ₀ => ?_⟩
  obtain ⟨w, hw, hw₀, h, hh, e⟩ := key p hp r w₀ hr (hE.lift τ (discOverMap r) hτ)
    (IsPullback.lift_snd _ _ _ _) (hE.hom_ext
      (by rw [Category.assoc, hE.lift_fst, hτ₀, Category.assoc])
      (by rw [Category.assoc, hE.lift_snd, Category.assoc, hs, ← discOverMap_comp, hr,
        discOverMap_comp]))
  refine ⟨w, hw, hw₀, h, hh, ?_⟩
  have e' := congrArg (· ≫ E.pullbackFst d) e
  simp only [Category.assoc, E.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd,
    hE.lift_fst] at e'
  exact e'

variable {X : Over (Spec (CommRingCat.of k))} [QuasiCompact X.hom] {C : DiscCover X}

/-- A versal section on the disc of a versal family gives a versal bundle with a section, from which
the bundles with a section under the family come. -/
theorem exists_glueing_of_section {a : BunPoint X (hopfGroup k H)}
    (ha : (bunStack X (hopfGroup k H)).HasInfinitesimalLifting a) {W : CommAlgCat.{u} k}
    {v : a.algebra ⟶ W} (hv : v.hom.toRingHom.Smooth)
    (hv' : Function.Surjective (PrimeSpectrum.comap v.hom.toRingHom))
    {K : ∀ A : CommAlgCat.{u} k, Set (C.disc.obj (op A) ⟶ hopfGroup k H)}
    {σ : C.disc.obj (op W) ⟶ a.torsor.tot}
    (hσ : σ ≫ a.torsor.proj = C.disc.map v.op ≫ C.discMap.app (op a.algebra))
    (key : ∀ ⦃A A₀ : CommAlgCat.{u} k⦄ (p : A ⟶ A₀), Function.Surjective p.hom →
      ∀ (r : a.algebra ⟶ A) (w₀ : W ⟶ A₀), r ≫ p = v ≫ w₀ →
        ∀ τ : C.disc.obj (op A) ⟶ a.torsor.tot,
          τ ≫ a.torsor.proj = C.disc.map r.op ≫ C.discMap.app (op a.algebra) →
            C.disc.map p.op ≫ τ = C.disc.map w₀.op ≫ σ → ∃ w : W ⟶ A, v ≫ w = r ∧ w ≫ p = w₀ ∧
              ∃ h ∈ K A, lift τ h ≫ a.torsor.act = C.disc.map w.op ≫ σ)
    (hC : ∀ {Y : Over (Spec (CommRingCat.of k))}
      (f g : C.disc.obj (op (CommAlgCat.of k PUnit.{u + 1})) ⟶ Y), f = g) :
    ∃ (P : OffPoint (hopfGroup k H) C) (M : Glueing P) (n : a ⟶ M.toBun),
      n.map.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap n.map.hom.toRingHom) ∧
      P.IsVersal (squareZeroThickenings k) K ∧
      ∀ {Q : OffPoint (hopfGroup k H) C} (F : Glueing Q) (r : a ⟶ F.toBun),
        ∃ h ∈ K Q.algebra, ∃ n' : P ⟶ Q.move (C.toDisc.app (op Q.algebra) ≫ h),
          n.map ≫ n'.map = r.map := by
  obtain ⟨R, E⟩ := a
  obtain ⟨E', ⟨e⟩⟩ : ∃ E' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op W)),
      Nonempty (MapOver (X ◁ (algSpec (.of k)).map v.op) E' E) := ⟨_, ⟨.ofPullback _ _⟩⟩
  obtain ⟨s, hs, hse⟩ : ∃ s : C.disc.obj (op W) ⟶ E'.tot, s ≫ E'.proj = C.discMap.app (op W) ∧
      s ≫ e.hom = σ := ⟨e.isPullback.lift σ _ (hσ.trans (C.discMap.naturality v.op)),
        IsPullback.lift_snd _ _ _ _, IsPullback.lift_fst _ _ _ _⟩
  let b : BunPoint X (hopfGroup k H) := ⟨W, E'⟩
  let M := Glueing.ofFrame (C := C) b s hs
  have hP : (OffPoint.ofFrame (C := C) b s hs).IsVersal (squareZeroThickenings k) K := by
    refine isVersal_ofTorsor (C := C) (R := R) (W := W) v e hs ?_
      fun A A₀ f hf r w₀ hr τ hτ hτ₀ => ?_
    · intro A A₀ f hf N N₀ q w₀ t₀
      obtain ⟨g, hg⟩ := ha (t := (⟨A, N⟩ : BunPoint X (hopfGroup k H)))
        (t₀ := (⟨A₀, N₀⟩ : BunPoint X (hopfGroup k H))) ⟨f, q⟩ hf.1 hf.2 ⟨w₀, t₀⟩
      exact ⟨g.map, g.torsor, congrArg BunPoint.Hom.map hg, congrArg (fun z => z.torsor.hom) hg⟩
    · rw [hse] at hτ₀ ⊢
      exact key f hf.1 r w₀ hr τ hτ hτ₀
  let v' : (⟨R, E⟩ : BunPoint X (hopfGroup k H)) ⟶ M.toBun := ⟨v, e⟩
  refine ⟨_, M, v', hv, hv', hP, fun {Q} F r => ?_⟩
  let z (B : CommAlgCat.{u} k) : B ⟶ CommAlgCat.of k PUnit.{u + 1} :=
    CommAlgCat.ofHom { toFun := fun _ => ⟨⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
                       map_zero' := rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  have hr : F.frame ≫ F.torsor.proj = C.discMap.app (op Q.algebra) := F.frame_proj
  obtain ⟨w, hw, -, h, hh, hτ⟩ := key (z Q.algebra) (fun _ => ⟨0, rfl⟩) r.map (z W) rfl
    (F.frame ≫ r.torsor.hom) (by
      rw [Category.assoc, r.torsor.isPullback.w, reassoc_of% hr]
      exact (C.discMap.naturality r.map.op).symm) (hC _ _)
  let t' := e.lift r.torsor (X ◁ (algSpec (.of k)).map w.op) (by
    rw [← MonoidalCategory.whiskerLeft_comp, ← Functor.map_comp, ← op_comp, hw])
  have ht' : t'.hom ≫ e.hom = r.torsor.hom := MapOver.lift_hom_fst _ _ _ _
  have hf : (lift F.frame h ≫ F.torsor.act) ≫ t'.hom = C.disc.map w.op ≫ s := by
    refine e.isPullback.hom_ext ?_ ?_
    · rw [Category.assoc, ht', lift_act_comp_hom, hτ, Category.assoc, hse]
    · rw [Category.assoc, t'.isPullback.w, Category.assoc, reassoc_of% F.torsor.act_proj,
        lift_fst_assoc, reassoc_of% hr, Category.assoc, hs]
      exact (C.discMap.naturality w.op).symm
  obtain ⟨n, hn, -⟩ := M.exists_hom_of_frame (F.reframe h rfl) w t' hf
  exact ⟨h, hh, n, (congrArg (v ≫ ·) hn).trans hw⟩

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  (ht : IsUniformizerAt x t)

/-- **Versal sections of a versal family** on the disc, and the bundles with a section on the disc
that come from them. -/
theorem exists_isVersal_glueing {a : BunPoint X (hopfGroup k H)}
    (ha : (bunStack X (hopfGroup k H)).HasInfinitesimalLifting a) {m : ℕ} (hm : m ≠ 0) :
    ∃ (P : OffPoint (hopfGroup k H) (pointCover ht)) (M : Glueing P) (v : a ⟶ M.toBun),
      v.map.hom.toRingHom.Smooth ∧ Function.Surjective (PrimeSpectrum.comap v.map.hom.toRingHom) ∧
      P.IsVersal (squareZeroThickenings k) (levelArcs (hopfGroup k H) m) ∧
      ∀ {Q : OffPoint (hopfGroup k H) (pointCover ht)} (F : Glueing Q) (r : a ⟶ F.toBun),
        ∃ h ∈ levelArcs (hopfGroup k H) m Q.algebra,
          ∃ n : P ⟶ Q.move ((pointCover ht).toDisc.app (op Q.algebra) ≫ h),
            v.map ≫ n.map = r.map := by
  obtain ⟨W, v, σ, hv, hv', hσ, key⟩ :=
    exists_levelSection_along a.torsor (discMapOver ht a.algebra) hm
  have : IsEmpty (discOver k PUnit.{u + 1}).left :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (PowerSeries PUnit.{u + 1})))
  exact exists_glueing_of_section (C := pointCover ht) ha hv hv' hσ key fun f g =>
    Over.OverMorphism.ext ((isInitialOfIsEmpty (X := (discOver k PUnit.{u + 1}).left)).hom_ext
      f.left g.left)

end ClassicalLanglands

end
