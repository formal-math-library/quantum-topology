import Canon.Lemmas.MainEquivalence.Levels.VersalGlueings
import Canon.Lemmas.MainEquivalence.Levels.LevelSections
import Canon.Lemmas.MainEquivalence.Uniformisation.VersalFrames
import Canon.MainEquivalence.FramedLoops

/-!
# Versal bundles with jets of sections

A versal bundle with the universal jet of its section on the disc is versal for bundles with
sections on the disc, up to arcs that are the unit to the order of the jets.

## Main results

* `ClassicalLanglands.Glueing.isVersal`: versal bundles with a section.
* `SatakeTheory.MainEquivalence.isVersal_jetLoop`: versal bundles with the universal jet.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor DerivedGeometry.ClassicalPrestack HopfAlgebra LanglandsStatement
open ClassicalLanglands SatakeTheory.OneLabel
open scoped MonObj PowerSeries

namespace ClassicalLanglands

/-- Arcs that agree to order `m` differ by one that is the unit to this order. -/
theorem inv_mul_mem_levelArcs {k : Type u} [Field k] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {m : ℕ} {A : CommAlgCat.{u} k} {g h : discOver k A ⟶ G}
    (e : truncatedι A m ≫ g = truncatedι A m ≫ h) : g⁻¹ * h ∈ levelArcs G m A := by
  change truncatedι A m ≫ (g⁻¹ * h) = 1
  rw [MonObj.comp_mul, GrpObj.comp_inv, e, inv_mul_cancel]

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {P : OffPoint (hopfGroup k H) C} (M : Glueing P) {S : MorphismProperty (CommAlgCat.{u} k)}
  {K : ∀ A : CommAlgCat.{u} k, Set (C.disc.obj (op A) ⟶ hopfGroup k H)}

/-- Versal bundles with a section are glued from versal families off the point. -/
theorem Glueing.isVersal (h : (OffPoint.ofTorsor M.torsor M.frame M.frame_proj).IsVersal S K) :
    P.IsVersal S K := by
  let N : Glueing (OffPoint.ofTorsor M.torsor M.frame M.frame_proj) :=
    ⟨M.torsor, .ofPullback _ _, M.frame, M.frame_proj,
      OffPoint.framePoint_fst M.torsor M.frame M.frame_proj⟩
  have h1 : M.frame ≫ (𝟙 M.toBun : M.toBun ⟶ M.toBun).torsor.hom =
      C.disc.map (𝟙 M.toBun : M.toBun ⟶ M.toBun).map.op ≫ M.frame :=
    (Category.comp_id _).trans
      ((congrArg (· ≫ M.frame) (C.disc.map_id _)).trans (Category.id_comp _)).symm
  let i : OffPoint.ofTorsor M.torsor M.frame M.frame_proj ⟶ P := N.restrictHom M (𝟙 M.toBun) h1
  let j : P ⟶ OffPoint.ofTorsor M.torsor M.frame M.frame_proj := M.restrictHom N (𝟙 M.toBun) h1
  have hij : j ≫ i = 𝟙 P := M.hom_injective M (by
    rw [← M.hom_comp N M, N.hom_restrictHom, M.hom_restrictHom, M.hom_id]
    exact Category.id_comp _)
  intro Q Q₀ q hq n₀
  obtain ⟨g, hg, n, hn, hn'⟩ := h q hq (i ≫ n₀)
  refine ⟨g, hg, j ≫ n, ?_, ?_⟩
  · rw [OffPoint.comp_map, Category.assoc, hn, ← OffPoint.comp_map, ← Category.assoc, hij,
      Category.id_comp]
  · have h1 : q.torsor.hom ≫ n.torsor.hom ≫ j.torsor.hom =
      (n₀.torsor.hom ≫ i.torsor.hom) ≫ j.torsor.hom := by
      rw [← Category.assoc, hn']
      rfl
    refine h1.trans ((Category.assoc _ _ _).trans ?_)
    exact (congrArg (fun z : P ⟶ P => n₀.torsor.hom ≫ z.torsor.hom) hij).trans (Category.comp_id _)

variable [QuasiCompact X.hom] (F : Glueing P) {W : CommAlgCat.{u} k} (v : P.algebra ⟶ W)
  (a : C.disc.obj (op W) ⟶ hopfGroup k H) {b : C.meet.obj (op W) ⟶ hopfGroup k H}
  (hb : C.toDisc.app (op W) ≫ a = b)

include hb in
/-- **A versal bundle with a versal change of its section** is versal for bundles with sections. -/
theorem Glueing.isVersal_push
    (hF : HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) F.toBun)
    (hL : ∀ ⦃A A₀ : CommAlgCat.{u} k⦄ (f : A ⟶ A₀), squareZeroThickenings k f →
      ∀ (r : P.algebra ⟶ A) (w₀ : W ⟶ A₀), r ≫ f = v ≫ w₀ → ∀ c : C.disc.obj (op A) ⟶ hopfGroup k H,
        C.disc.map f.op ≫ c = C.disc.map w₀.op ≫ a → ∃ w : W ⟶ A, v ≫ w = r ∧ w ≫ f = w₀ ∧
          c⁻¹ * (C.disc.map w.op ≫ a) ∈ K A) :
    ((P.push v).move b).IsVersal (squareZeroThickenings k) K := by
  obtain ⟨G⟩ := Glueing.nonempty (P.push v)
  obtain ⟨e, -, he⟩ := F.exists_mapOver G (P.toPush v)
  have he : G.frame ≫ e.hom = C.disc.map v.op ≫ F.frame := he
  let M : Glueing ((P.push v).move b) := G.reframe a hb
  have hM {B : CommAlgCat.{u} k} (w : W ⟶ B) {r : P.algebra ⟶ B} (hw : v ≫ w = r) :
      C.disc.map w.op ≫ M.frame ≫ e.hom =
        lift (C.disc.map r.op ≫ F.frame) (C.disc.map w.op ≫ a) ≫ F.torsor.act := by
    have h1 : M.frame ≫ e.hom = lift (G.frame ≫ e.hom) a ≫ F.torsor.act := lift_act_comp_hom e _ _
    rw [h1, he, comp_lift_assoc, ← hw, op_comp, Functor.map_comp, Category.assoc]
  refine M.isVersal (isVersal_ofTorsor (Φ := 𝟭 _) v e M.frame_proj ?_ ?_)
  · intro A A₀ f hf N N₀ q w₀ t₀
    let b : (⟨A, N⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨A₀, N₀⟩ := ⟨f, q⟩
    let c : F.toBun ⟶ (⟨A₀, N₀⟩ : BunPoint X (hopfGroup k H)) := ⟨w₀, t₀⟩
    obtain ⟨g, hg⟩ := hF b hf.1 hf.2 c
    exact ⟨g.map, g.torsor, congrArg BunPoint.Hom.map hg, congrArg (fun z => z.torsor.hom) hg⟩
  · intro A A₀ f hf r w₀ hr τ hτ hτ'
    obtain ⟨c, hc⟩ := F.torsor.exists_lift_comp_act_eq (r := C.disc.map r.op ≫ F.frame) (s := τ) (by
      rw [Category.assoc, F.frame_proj, hτ])
    obtain ⟨w, hw, hw', h⟩ := hL f hf r w₀ hr c (F.torsor.eq_of_lift_comp_act_eq
      (r := C.disc.map (r ≫ f).op ≫ F.frame) (by
        refine Eq.trans ?_ (hτ'.trans (hM w₀ hr.symm))
        rw [← hc, comp_lift_assoc, op_comp, Functor.map_comp, Category.assoc]))
    refine ⟨w, hw, hw', _, h, ?_⟩
    refine Eq.trans ?_ (hM w hw).symm
    rw [← hc, ← F.torsor.action.act_mul, mul_inv_cancel_left]

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

section Jets

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FormallySmooth k H] {m : ℕ} {R A A₀ : CommAlgCat.{u} k} {f : A ⟶ A₀} {r : R ⟶ A}
  {w₀ : jetBase H R m ⟶ A₀} (hr : r ≫ f = ofBase H R m ≫ w₀) (c : H →ₐ[k] A⟦X⟧)
  (hc : (PowerSeries.mapAlgHom f.hom).comp c =
    (PowerSeries.mapAlgHom w₀.hom).comp (jetArc (ofJets H R m)).val.ofConv)

include hr hc in
/-- Points of a base with jets lift with the arcs of the jets. -/
theorem exists_lift_jetBase : ∃ w : jetBase H R m ⟶ A, ofBase H R m ≫ w = r ∧ w ≫ f = w₀ ∧
    ∀ a, ∀ n < m, PowerSeries.coeff n (c a) = PowerSeries.coeff n
      (PowerSeries.mapAlgHom w.hom ((jetArc (ofJets H R m)).val.ofConv a)) := by
  obtain ⟨ψ, hψ⟩ := JetAlgebra.exists_of_truncated (m := m) (fun a => c a) (fun a b n _ => by simp)
    (fun r a n _ => by rw [map_smul]; rfl) (fun n _ => by rw [map_one]) fun a b n _ => by
      rw [map_mul]
  let w : jetBase H R m ⟶ A := CommAlgCat.ofHom
    (Algebra.TensorProduct.lift r.hom ψ fun _ _ => .all _ _)
  have hw (x : JetAlgebra k H m) : w.hom (ofJets H R m x) = ψ x :=
    AlgHom.congr_fun (Algebra.TensorProduct.lift_comp_includeRight _ _ fun _ _ => .all _ _) x
  have hw' : ofBase H R m ≫ w = r := CommAlgCat.hom_ext
    (Algebra.TensorProduct.lift_comp_includeLeft _ _ fun _ _ => .all _ _)
  have hj (a : H) {n : ℕ} (hn : n < m) {B : CommAlgCat.{u} k} (v : jetBase H R m ⟶ B) :
      PowerSeries.coeff n (PowerSeries.mapAlgHom v.hom ((jetArc (ofJets H R m)).val.ofConv a)) =
        v.hom (ofJets H R m (JetAlgebra.coordinate a n)) :=
    (PowerSeries.coeff_map _ _ _).trans (congrArg v.hom (coeff_jetArc _ a hn))
  refine ⟨w, hw', CommAlgCat.hom_ext (jetBase_algHom_ext (fun s => ?_) fun a n hn => ?_),
    fun a n hn => ?_⟩
  · exact (congrArg (fun z : R ⟶ A₀ => z.hom s) (congrArg (· ≫ f) hw')).trans
      (congrArg (fun z : R ⟶ A₀ => z.hom s) hr)
  · have h (v : jetBase H R m →ₐ[k] A₀) :
        v (jetCoordinate 1 n a) = v (ofJets H R m (JetAlgebra.coordinate a n)) := by
      simp [jetCoordinate]
    refine (h _).trans (((congrArg f.hom ((hw _).trans (hψ a n hn))).trans ?_).trans (h _).symm)
    rw [← hj a hn w₀]
    exact (PowerSeries.coeff_map _ _ _).symm.trans
      (congrArg (PowerSeries.coeff n) (AlgHom.congr_fun hc a))
  · rw [hj a hn, hw, hψ a n hn]

end Jets

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {P : OffPoint (hopfGroup k H) (pointCover ht)} {m : ℕ}
  (hP : ∀ E : Glueing P, HasInfinitesimalLifting (X := bunStack X (hopfGroup k H)) E.toBun)

include hP in
/-- **A versal bundle with the universal jet of its section** is versal for bundles with sections
on the disc, up to arcs that are the unit to the order of the jets. -/
theorem isVersal_jetLoop :
    ((P.push (ofBase H P.algebra m)).move (loopSection k H _ (jetLoop (𝟙 _)))).IsVersal
      (fun (A A₀ : CommAlgCat.{u} k) (f : A ⟶ A₀) => Function.Surjective f.hom ∧
        ∀ x y, f.hom x = 0 → f.hom y = 0 → x * y = 0) (levelArcs (hopfGroup k H) m) := by
  obtain ⟨F⟩ := Glueing.nonempty P
  let a : ArcGroup k H (jetBase H P.algebra m) := jetArc (ofJets H P.algebra m)
  refine F.isVersal_push (ofBase H P.algebra m) (algHomEquivSpec a.val.ofConv)
    (loopSection_toLoopGroup k H _ a).symm (hP F) fun A A₀ f _ r w₀ hr c hc => ?_
  obtain ⟨c, rfl⟩ := algHomEquivSpec.surjective c
  obtain ⟨w, hw, hw', hj⟩ := exists_lift_jetBase hr c (algHomEquivSpec.injective
    ((algHomEquivSpec_comp _ _).trans (hc.trans (algHomEquivSpec_comp _ _).symm)))
  refine ⟨w, hw, hw', ?_⟩
  let p := (TruncatedDisc.ofSeries : A⟦X⟧ →ₐ[A] TruncatedDisc A m).restrictScalars k
  have h1 : truncatedι A m ≫ algHomEquivSpec c =
      truncatedι A m ≫ discOverMap w ≫ algHomEquivSpec a.val.ofConv := by
    have h2 : p.comp c = p.comp ((PowerSeries.mapAlgHom w.hom).comp a.val.ofConv) :=
      AlgHom.ext fun y => TruncatedDisc.ext_coeff fun n hn =>
        (TruncatedDisc.coeff_ofSeries hn _).trans
          ((hj y n hn).trans (TruncatedDisc.coeff_ofSeries hn _).symm)
    have h3 := congrArg algHomEquivSpec h2
    rwa [algHomEquivSpec_comp, algHomEquivSpec_comp, algHomEquivSpec_comp] at h3
  exact inv_mul_mem_levelArcs h1

end SatakeTheory.MainEquivalence

end
