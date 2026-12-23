import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Canon.Lemmas.MainEquivalence.Levels.ConjugateArcs
import Canon.Lemmas.MainEquivalence.Levels.LevelFrames
import Canon.Lemmas.MainEquivalence.Levels.RelativeCharts
import Canon.Lemmas.MainEquivalence.Uniformisation.InducedMoves
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopValue
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.SelfDual
import Canon.Lemmas.SatakeTheory.PointWindow.LandedWindows
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion
import Canon.MainEquivalence.DiscFrame

/-!
# Charts near bundles that differ by a loop

Let a loop at a rational point of a curve change a bundle with a section on the disc into another
one. A smooth chart of the stack of bundles near the second bundle gives one near the first, all of
whose members are changed by this loop into members of the given chart.

## Main result

* `SatakeTheory.MainEquivalence.exists_chart_of_loop`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement Opposite SatakeTheory.OneLabel DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.OffPoint (moveHom moveTo moveMul)
open scoped MonObj

namespace ClassicalLanglands.OffPoint

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X}
  {P Q : OffPoint G C}

/-- A torsor with a point does not change when the point is moved by a loop and back. -/
theorem exists_hom_move_inv (P : OffPoint G C) {g h : C.meet.obj (op P.algebra) ⟶ G}
    (w : g * h = 1) : (∃ m : (P.move g).move h ⟶ P, m.map = 𝟙 P.algebra) ∧
      ∃ m : P ⟶ (P.move g).move h, m.map = 𝟙 P.algebra := by
  obtain ⟨n, hn⟩ := exists_moveMul P g h
  let m : (P.move g).move h ⟶ P := n ≫ moveTo (𝟙 P) (by rw [w, MonObj.comp_one])
  have hm : m.map = 𝟙 P.algebra := (Category.comp_id _).trans hn
  exact ⟨⟨m, hm⟩, exists_factor m (𝟙 _) ((congrArg (· ≫ 𝟙 P.algebra) hm).trans
    (Category.comp_id _)).symm⟩

variable {g h : C.meet.obj (op Q.algebra) ⟶ G} {e : Q.algebra ⟶ P.algebra}

/-- The inverse loops take the point back. -/
theorem exists_hom_of_move_move (n : P ⟶ (Q.move g).move h) (he : e ≫ n.map = 𝟙 Q.algebra) :
    ∃ s : P.move (C.meet.map e.op ≫ (g * h)⁻¹) ⟶ Q, s.map = n.map := by
  obtain ⟨m, hm⟩ := exists_moveMul Q g h
  obtain ⟨⟨m', hm'⟩, -⟩ := exists_hom_move_inv Q (mul_inv_cancel (g * h))
  have h₁ : (n ≫ m).map = n.map := (congrArg (n.map ≫ ·) hm).trans (Category.comp_id _)
  refine ⟨moveHom (n ≫ m) (map_comp_loop _ (h₁ ▸ he)) ≫ m', ?_⟩
  exact (congrArg₂ (· ≫ ·) h₁ hm').trans (Category.comp_id _)

/-- One of the loops takes the point back up to the other one. -/
theorem nonempty_hom_move (s : P.move (C.meet.map e.op ≫ (g * h)⁻¹) ⟶ Q)
    (he : e ≫ s.map = 𝟙 Q.algebra) :
    Nonempty (P.move (C.meet.map e.op ≫ h⁻¹) ⟶ Q.move g) := by
  have h₁ : C.meet.map e.op ≫ h⁻¹ =
      (C.meet.map e.op ≫ (g * h)⁻¹) * (C.meet.map e.op ≫ g) := by
    rw [← MonObj.comp_mul, mul_inv_rev, inv_mul_cancel_right]
  rw [h₁]
  exact ⟨moveMul _ _ _ ≫ moveHom s (map_comp_loop _ he)⟩

end ClassicalLanglands.OffPoint

namespace ClassicalLanglands.Glueing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X} {P : OffPoint (hopfGroup k H) C}
  {b : BunPoint X (hopfGroup k H)}

/-- A map of bundles carries a section on the disc to one of the other bundle. -/
theorem exists_ofFrame (E : Glueing P) (q : E.toBun ⟶ b) :
    ∃ (s : C.disc.obj (op b.algebra) ⟶ b.torsor.tot)
      (hs : s ≫ b.torsor.proj = C.discMap.app (op b.algebra)),
        ∃ m : P ⟶ OffPoint.ofFrame b s hs, m.map = q.map := by
  have hs : (C.disc.map q.map.op ≫ E.frame) ≫ E.torsor.proj =
      C.discMap.app (op b.algebra) ≫ X ◁ (algSpec (.of k)).map q.map.op := by
    rw [Category.assoc, E.frame_proj]
    exact C.discMap.naturality q.map.op
  exact ⟨q.torsor.isPullback.lift _ _ hs, IsPullback.lift_snd _ _ _ _,
    E.restrictHom (.ofFrame b _ (IsPullback.lift_snd _ _ _ _)) q (IsPullback.lift_fst _ _ _ _), rfl⟩

/-- **The members of a family that a loop and an arc change** are changed by the loop into members
of the family. -/
theorem exists_ofFrame_hom_of_move [QuasiCompact X.hom] [Algebra.FiniteType k H] (M : Glueing P)
    {l : C.meet.obj (op b.algebra) ⟶ hopfGroup k H} {a : C.disc.obj (op b.algebra) ⟶ hopfGroup k H}
    {e : b.algebra ⟶ P.algebra}
    (E : Glueing (P.move (C.meet.map e.op ≫ (l * (C.toDisc.app _ ≫ a))⁻¹))) (q : E.toBun ⟶ b)
    (he : e ≫ q.map = 𝟙 b.algebra) :
    ∃ (s : C.disc.obj (op b.algebra) ⟶ b.torsor.tot)
      (hs : s ≫ b.torsor.proj = C.discMap.app (op b.algebra))
      (F : Glueing ((OffPoint.ofFrame b s hs).move l)), Nonempty (M.toBun ⟶ F.toBun) := by
  obtain ⟨s, hs, m, hm⟩ := E.exists_ofFrame q
  obtain ⟨F⟩ := Glueing.nonempty ((OffPoint.ofFrame b s hs).move l)
  have he' : e ≫ m.map = 𝟙 b.algebra := hm ▸ he
  obtain ⟨m'⟩ := OffPoint.nonempty_hom_move (Q := OffPoint.ofFrame b s hs) m he'
  refine ⟨s, hs, F, ⟨(M.reframe (C.disc.map e.op ≫ a⁻¹) ?_).hom F m'⟩⟩
  have h : C.toDisc.app (op b.algebra) ≫ a⁻¹ = (C.toDisc.app _ ≫ a)⁻¹ := GrpObj.comp_inv _ _
  rw [← h]
  exact (C.toDisc.naturality_assoc e.op a⁻¹).symm

end ClassicalLanglands.Glueing

/-- **Loops of bounded level, times arcs, carry arcs that are the unit to high order to arcs.** -/
theorem ClassicalLanglands.exists_conj_of_hasLevel {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N m : ℕ} {B A : CommAlgCat.{u} k}
    {g : LoopGroup k H B} (hg : HasLevel ρ N g) (hm : 2 * N ≤ m)
    (b : discOver k B ⟶ hopfGroup k H) (f : B ⟶ A) {h : discOver k A ⟶ hopfGroup k H}
    (hh : h ∈ levelArcs (hopfGroup k H) m A) :
    ∃ h' : discOver k A ⟶ hopfGroup k H, puncturedDiscInclusion k A ≫ h' =
      (puncturedDiscOverMap f ≫ (loopSection k H B g * (puncturedDiscInclusion k B ≫ b))) *
        (puncturedDiscInclusion k A ≫ h) *
      (puncturedDiscOverMap f ≫ (loopSection k H B g * (puncturedDiscInclusion k B ≫ b)))⁻¹ := by
  obtain ⟨a, rfl⟩ := algHomEquivSpec.surjective b
  have hl : loopSection k H B (g * ArcGroup.toLoopGroup k H B (Points.ofAlgHom k H a)) =
      loopSection k H B g * (puncturedDiscInclusion k B ≫ algHomEquivSpec a) :=
    (loopSection_mul k H B _ _).trans (congrArg (_ * ·) (loopSection_toLoopGroup k H B _))
  rw [← hl, puncturedDiscOverMap_loopSection]
  exact exists_conj_levelArcs ((hg.mul_toLoopGroup _).map f.hom) hm hh

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

omit [CharZero k] [Algebra.FiniteType k H] in
/-- **Versal families up to arcs that are the unit to high order** are charts after a change by the
inverse of a loop over the field. -/
theorem hasInfinitesimalLifting_of_isVersal [Algebra.Smooth k H] {ρ : MatrixRealisation k H}
    {N m : ℕ} {g : LoopGroup k H k} (hg : OneLabel.HasLevel ρ N g) (hm : 2 * N ≤ m)
    (b : discOver k (CommAlgCat.of k k) ⟶ hopfGroup k H)
    {P : OffPoint (hopfGroup k H) (pointCover ht)}
    (hP : P.IsVersal (squareZeroThickenings k) (levelArcs (hopfGroup k H) m))
    {l : (pointCover ht).meet.obj (op (.of k k)) ⟶ hopfGroup k H}
    (hl : l = loopSection k H (.of k k) g * (puncturedDiscInclusion k (CommAlgCat.of k k) ≫ b))
    {e : CommAlgCat.of k k ⟶ P.algebra}
    (M : Glueing (P.move ((pointCover ht).meet.map e.op ≫ l⁻¹))) :
    HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) M.toBun := by
  obtain ⟨-, m, hm'⟩ := OffPoint.exists_hom_move_inv P
    (g := (pointCover ht).meet.map e.op ≫ l⁻¹) (h := (pointCover ht).meet.map e.op ≫ l)
    (by rw [← MonObj.comp_mul, inv_mul_cancel, MonObj.comp_one])
  refine HasRelativeLifting.hasInfinitesimalLifting (W := bunStack X (hopfGroup k H))
    (M.hasRelativeLifting_of_isVersal hP m e ?_ l rfl fun A f h hh => ?_)
  · have h : Algebra.TensorProduct.productMap e.hom m.map.hom =
        (Algebra.TensorProduct.lid k P.algebra).toAlgHom := by
      rw [hm', Subsingleton.elim e.hom (Algebra.ofId k P.algebra)]
      exact Algebra.TensorProduct.ext' fun c x => (Algebra.smul_def c x).symm
    exact h ▸ RingHom.FormallySmooth.of_bijective (Algebra.TensorProduct.lid k _).bijective
  · subst hl
    exact exists_conj_of_hasLevel hg hm b f hh

/-- **A chart near a bundle from a chart near another one** that differs by a loop. -/
theorem exists_chart_of_loop (r : DiscFrame ht ⟨.of k k, T⟩) (g : LoopGroup k H k)
    (F : Glueing ((OffPoint.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ r.hom r.hom_proj).move
      (loopSection k H (.of k k) g)))
    {a : BunPoint X (hopfGroup k H)} [Algebra.Smooth k a.algebra]
    (ha : HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) a) (n : a ⟶ F.toBun) :
    ∃ (c : BunPoint X (hopfGroup k H)) (_ : Algebra.Smooth k c.algebra),
      HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) c ∧ Nonempty (c ⟶ ⟨.of k k, T⟩) ∧
      ∀ T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k))),
        (c ⟶ ⟨.of k k, T'⟩) → ∃ (r' : DiscFrame ht ⟨.of k k, T'⟩)
          (F' : Glueing ((OffPoint.ofFrame (C := pointCover ht) ⟨.of k k, T'⟩ r'.hom
            r'.hom_proj).move (loopSection k H (.of k k) g))), Nonempty (a ⟶ F'.toBun) := by
  have : Algebra.Smooth k H := smooth_of_charZero
  obtain ⟨ρ, -⟩ := exists_isSelfDual (k := k) (H := H)
  obtain ⟨N, hN⟩ := exists_hasLevel ρ g
  obtain ⟨P, M, v, hv, -, hP, key⟩ := exists_isVersal_glueing ht ha (m := 2 * N + 1) (by omega)
  obtain ⟨b, hb, n', -⟩ := key F n
  let e : .of k k ⟶ P.algebra := CommAlgCat.ofHom (Algebra.ofId k P.algebra)
  have he (f : P.algebra ⟶ .of k k) : e ≫ f = 𝟙 _ := CommAlgCat.hom_ext (Subsingleton.elim _ _)
  obtain ⟨s, -⟩ := OffPoint.exists_hom_of_move_move n' (he _)
  let l : (pointCover ht).meet.obj (op (.of k k)) ⟶ hopfGroup k H := loopSection k H (.of k k) g
  let b' : (pointCover ht).meet.obj (op (.of k k)) ⟶ hopfGroup k H :=
    (pointCover ht).toDisc.app (op (.of k k)) ≫ b
  obtain ⟨M₁⟩ := Glueing.nonempty (P.move ((pointCover ht).meet.map e.op ≫ (l * b')⁻¹))
  have : Algebra.Smooth k P.algebra := RingHom.smooth_algebraMap.1
    (v.map.hom.comp_algebraMap ▸ (RingHom.smooth_algebraMap.2 ‹Algebra.Smooth k a.algebra›).comp hv)
  have hM₁ := hasInfinitesimalLifting_of_isVersal (hN N le_rfl) (by omega) b hP rfl M₁
  refine ⟨M₁.toBun, this, hM₁, ⟨M₁.hom (Glueing.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ r.hom
    r.hom_proj) s⟩, fun T' q => ?_⟩
  obtain ⟨r', hr', F', ⟨m⟩⟩ := Glueing.exists_ofFrame_hom_of_move (C := pointCover ht)
    (b := ⟨CommAlgCat.of k k, T'⟩) (l := l) (a := b) (e := e) M M₁ q (he q.map)
  exact ⟨⟨r', hr'⟩, F', ⟨v ≫ m⟩⟩

end SatakeTheory.MainEquivalence

end
