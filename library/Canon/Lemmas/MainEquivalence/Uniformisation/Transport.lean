import Canon.Lemmas.MainEquivalence.Uniformisation.CovectorValues

/-!
# Covectors of a bundle that is changed by a loop

Let a bundle be glued from a torsor on the open part with a point near the disc, and let a loop move
the point.  The deformations of the two bundles off the disc are the same.  So a covector of the new
bundle takes values on the deformations of the old one with a section on the disc.  If these values
do not depend on the section, that is, if the covector kills the loops that are conjugate to loops
on the disc, then they are those of exactly one covector of the old bundle.

## Main definitions and results

* `ClassicalLanglands.Glueing.IsRegular`: the covector kills the conjugates of loops on the disc.
* `ClassicalLanglands.Glueing.Agree`: the covectors of both bundles have the same values.
* `ClassicalLanglands.Glueing.IsRegular.existsUnique_agree`: the covector of the old bundle.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace ClassicalLanglands

/-- Sections of bundles on the disc lift along square-zero extensions. -/
def DiscCover.LiftsFrames {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    (C : DiscCover X) (G : Over (Spec (CommRingCat.of k))) [GrpObj G] : Prop :=
  ∀ ⦃A K : CommAlgCat.{u} k⦄ (p : A ⟶ K), Function.Surjective p.hom →
    (∀ a b, p.hom a = 0 → p.hom b = 0 → a * b = 0) →
    ∀ (T : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))) (s₀ : C.disc.obj (op K) ⟶ T.tot),
      s₀ ≫ T.proj = C.disc.map p.op ≫ C.discMap.app (op A) →
        ∃ s, s ≫ T.proj = C.discMap.app (op A) ∧ C.disc.map p.op ≫ s = s₀

namespace Glueing

open OffPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [QuasiCompact X.hom] {P : OffPoint (LanglandsStatement.hopfGroup k H) C}
  {h : C.meet.obj (op P.algebra) ⟶ LanglandsStatement.hopfGroup k H} {E : Glueing (P.move h)}
  (φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun)

/-- A covector of the bundle changed by a loop is regular on the old bundle if it vanishes on the
loops that are conjugate to loops on the disc. -/
def IsRegular : Prop :=
  ∀ (d : C.disc.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H)
    (g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H)
    (w : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1),
    C.disc.map (ofDualNumbers P.algebra).op ≫ d = 1 →
    g = (C.meet.map (toDualNumbers P.algebra).op ≫ h)⁻¹ *
      (C.toDisc.app (op (dualNumbers P.algebra)) ≫ d) *
        (C.meet.map (toDualNumbers P.algebra).op ≫ h) → loopValue φ g w = 0

variable {Q Q' : OffPoint (LanglandsStatement.hopfGroup k H) C} (F : Glueing Q) (F' : Glueing Q')
  (E' : Glueing P)

variable {φ} in
/-- A regular covector takes the same values on bundles that differ by the section on the disc. -/
theorem IsRegular.value_eq (hφ : IsRegular φ) {t : F.toBun ⟶ F'.toBun} {n : Q ⟶ P} {n' : Q' ⟶ P}
    (ht : t ≫ F'.hom E' n' = F.hom E' n) {i : P.algebra ⟶ Q.algebra} {i' : P.algebra ⟶ Q'.algebra}
    (hi : i ≫ n.map = 𝟙 _) (hi' : i' ≫ n'.map = 𝟙 _) (hii : i ≫ t.map = i')
    {D : tangentVectors n.map.hom} {D' : tangentVectors n'.map.hom}
    (hD : ∀ a, (D : Q.algebra →ₗ[k] P.algebra) a = (D' : Q'.algebra →ₗ[k] P.algebra) (t.map.hom a))
    (hD' : ∀ a, (D' : Q'.algebra →ₗ[k] P.algebra) (i'.hom a) = 0) :
    value φ (moveHom n (map_comp_loop h hi)) D =
      value φ (moveHom n' (map_comp_loop h hi')) D' := by
  obtain ⟨d, w, m, hm, hmn⟩ := F.exists_reframe F' E' ht
  let g := C.toDisc.app (op Q'.algebra) ≫ d
  let h' := C.meet.map i'.op ≫ h
  have hg : C.meet.map n'.map.op ≫ g = 1 := by
    rw [reassoc_of% C.toDisc.naturality n'.map.op, w, MonObj.comp_one]
  have hh' : C.meet.map n'.map.op ≫ h' = h := map_comp_loop h hi'
  have hgh : C.meet.map n'.map.op ≫ (h'⁻¹ * g * h') = 1 := by
    rw [MonObj.comp_mul, MonObj.comp_mul, hg, GrpObj.comp_inv, hh', mul_one, inv_mul_cancel]
  let x : (Q'.move g).move h' ⟶ P.move h := moveHom (moveTo n' hg) hh'
  have h1 : value φ (moveHom n (map_comp_loop h hi)) D = value φ x D' := by
    refine Glueing.value_eq φ (m := moveHom m ?_) ?_ fun a => ?_
    · show _ = C.meet.map i'.op ≫ h
      rw [hm, ← hii, op_comp, Functor.map_comp, Category.assoc]
    · exact (moveHom_comp _ _ _ _).trans (moveHom_congr hmn _)
    · exact (hD a).trans (congrArg (fun f => (D' : Q'.algebra →ₗ[k] P.algebra) (f.hom a)) hm.symm)
  have h2 : value φ x D' = value φ (moveTo (moveHom n' hh') hgh) D' :=
    Glueing.value_eq φ (moveConj_comp n' hg hh' hgh) fun a => rfl
  -- the first-order part of the loop
  let δ : Q'.algebra ⟶ dualNumbers P.algebra := CommAlgCat.ofHom (expansionAlong n'.map.hom D')
  have hδ : δ ≫ ofDualNumbers P.algebra = n'.map := CommAlgCat.hom_ext (AlgHom.ext fun a =>
    fst_expansionAlong n'.map.hom D' a)
  have hiδ : i' ≫ δ = toDualNumbers P.algebra := CommAlgCat.hom_ext (AlgHom.ext fun a =>
    TrivSqZeroExt.ext ((fst_expansionAlong n'.map.hom D' _).trans
      (congrArg (fun f => f.hom a) hi')) ((snd_expansionAlong n'.map.hom D' _).trans (hD' a)))
  have hwδ : C.meet.map (ofDualNumbers P.algebra).op ≫ C.meet.map δ.op ≫ (h'⁻¹ * g * h') = 1 := by
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, hδ, hgh]
  rw [h1, h2]
  refine (value_moveTo φ (moveHom n' hh') hgh D' hwδ).trans ?_
  refine (congrArg (_ + ·) (hφ (C.disc.map δ.op ≫ d) _ hwδ ?_ ?_)).trans (add_zero _)
  · rw [← Category.assoc, ← Functor.map_comp, ← op_comp, hδ, w]
  · have e1 : C.meet.map δ.op ≫ h' = C.meet.map (toDualNumbers P.algebra).op ≫ h := by
      rw [← hiδ, op_comp, Functor.map_comp, Category.assoc]
    have e2 : C.meet.map δ.op ≫ g = C.toDisc.app (op (dualNumbers P.algebra)) ≫
        C.disc.map δ.op ≫ d := C.toDisc.naturality_assoc δ.op d
    exact (MonObj.comp_mul _ _ _).trans (congrArg₂ (· * ·) ((MonObj.comp_mul _ _ _).trans
      (congrArg₂ (· * ·) ((GrpObj.comp_inv _ _).trans (congrArg _ e1)) e2)) e1)

/-- Covectors of a bundle and of the bundle changed by a loop agree off the point when they take
the same values on the deformations that are changed by the constant loop. -/
def Agree (φ' : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E'.toBun) : Prop :=
  ∀ ⦃Q : OffPoint (LanglandsStatement.hopfGroup k H) C⦄ (n : Q ⟶ P) (i : P.algebra ⟶ Q.algebra)
    (hi : i ≫ n.map = 𝟙 _) (D : tangentVectors n.map.hom),
    (∀ a, (D : Q.algebra →ₗ[k] P.algebra) (i.hom a) = 0) →
      value φ' n D = value φ (moveHom n (map_comp_loop h hi)) D

variable {φ} in
/-- **A regular covector is one of the old bundle**: there is exactly one covector of the bundle
before the change by the loop that agrees with it off the point. -/
theorem IsRegular.existsUnique_agree (hC : C.LiftsFrames (LanglandsStatement.hopfGroup k H))
    (hφ : IsRegular φ) : ∃! φ', Agree φ E' φ' := by
  let G := LanglandsStatement.hopfGroup k H
  have sec {b : BunPoint X G} {p : b ⟶ E'.toBun} {i : P.algebra →ₐ[k] b.algebra}
      (hi : IsSplitThickening p.map.hom i) : CommAlgCat.ofHom i ≫ p.map = 𝟙 P.algebra :=
    CommAlgCat.hom_ext (AlgHom.ext fun a => hi.section_apply a)
  let r (b : BunPoint X G) (p : b ⟶ E'.toBun) (i : P.algebra →ₐ[k] b.algebra)
      (f : tangentVectors p.map.hom →ₗ[P.algebra] P.algebra) : Prop :=
    ∃ (s : C.disc.obj (op b.algebra) ⟶ b.torsor.tot)
      (hs : s ≫ b.torsor.proj = C.discMap.app (op b.algebra))
      (hsp : E'.frame ≫ p.torsor.hom = C.disc.map p.map.op ≫ s)
      (w : C.meet.map p.map.op ≫ C.meet.map (CommAlgCat.ofHom i).op ≫ h = h),
      f = value φ (moveHom ((Glueing.ofFrame b s hs).restrictHom E' p hsp) w)
  have hu : ∃! ξ : Covector (X := bunStack X G) E'.toBun, ∀ ⦃b : BunPoint X G⦄ (p : b ⟶ E'.toBun)
      (i : P.algebra →ₐ[k] b.algebra) (f : tangentVectors p.map.hom →ₗ[P.algebra] P.algebra)
      (D : tangentVectors p.map.hom), IsSplitThickening p.map.hom i → r b p i f →
        (∀ a, (D : b.algebra →ₗ[k] E'.toBun.algebra) (i a) = 0) → ξ.toFun p D = f D :=
    existsUnique_covector (X := bunStack X G) (x := E'.toBun) r
    (fun b p i hi => by
      obtain ⟨s, hs, hsp⟩ := hC p.map (fun a => ⟨i a, hi.section_apply a⟩) hi.mul_eq_zero b.torsor
        (E'.frame ≫ p.torsor.hom) (by
          rw [Category.assoc, p.torsor.isPullback.w, reassoc_of% E'.frame_proj]
          exact (C.discMap.naturality p.map.op).symm)
      exact ⟨_, s, hs, hsp.symm, map_comp_loop
        (n := (Glueing.ofFrame b s hs).restrictHom E' p hsp.symm) h
        (sec hi), rfl⟩)
    (fun d d' u p p' i i' f f' D D' hup hi hi' hii hD hD' hf hf' => by
      obtain ⟨s, hs, hsp, w, rfl⟩ := hf
      obtain ⟨s', hs', hsp', w', rfl⟩ := hf'
      exact hφ.value_eq (Glueing.ofFrame d s hs) (Glueing.ofFrame d' s' hs') E' (t := u)
        (n := (Glueing.ofFrame d s hs).restrictHom E' p hsp)
        (n' := (Glueing.ofFrame d' s' hs').restrictHom E' p' hsp')
        ((congrArg (u ≫ ·) ((Glueing.ofFrame d' s' hs').hom_restrictHom E' p' hsp')).trans
          (hup.trans ((Glueing.ofFrame d s hs).hom_restrictHom E' p hsp).symm)) (sec hi) (sec hi')
        (CommAlgCat.hom_ext (AlgHom.ext hii)) hD hD')
  refine (existsUnique_congr fun φ' => ⟨fun H Q n i hi D hD => ?_,
    fun H b p i f D hi hf hD => ?_⟩).1 hu
  · let K := P.algebra
    let δ : Q.algebra ⟶ dualNumbers K := CommAlgCat.ofHom (expansionAlong n.map.hom D)
    have hδ : n.map = δ ≫ ofDualNumbers K := CommAlgCat.hom_ext (AlgHom.ext fun a =>
      (fst_expansionAlong n.map.hom D a).symm)
    have hδ' (a) : (D : Q.algebra →ₗ[k] K) a = (dualVector K : dualNumbers K →ₗ[k] K) (δ.hom a) :=
      (snd_expansionAlong n.map.hom D a).symm
    have hiδ : i ≫ δ = toDualNumbers K := CommAlgCat.hom_ext (AlgHom.ext fun a =>
      TrivSqZeroExt.ext ((fst_expansionAlong n.map.hom D _).trans (congrArg (fun f => f.hom a) hi))
        ((snd_expansionAlong n.map.hom D _).trans (hD a)))
    let n' : Q.push δ ⟶ P := factor (Q.toPush δ) n (ofDualNumbers K) hδ
    have hn' : Q.toPush δ ≫ n' = n := comp_factor _ _ _ _
    have hi' : toDualNumbers K ≫ n'.map = 𝟙 K := rfl
    let F := (nonempty (Q.push δ)).some
    let F' := Glueing.ofFrame F.toBun F.frame F.frame_proj
    let m : OffPoint.ofFrame F.toBun F.frame F.frame_proj ⟶ P :=
      F'.restrictHom E' (F.hom E' n') (F.frame_hom E' n')
    have h1 : value φ' n D = value φ' n' (dualVector K) := Glueing.value_eq φ' hn' hδ'
    have h2 : value φ' n' (dualVector K) = value φ (moveHom m (map_comp_loop h hi'))
        (dualVector K) := (toFun_hom φ' F n' (dualVector K)).symm.trans
      (H (F.hom E' n') (TrivSqZeroExt.inlAlgHom k K K) _ (dualVector K)
        (isSplitThickening_fstHom k K K) ⟨F.frame, F.frame_proj, F.frame_hom E' n', _, rfl⟩
        fun a => rfl)
    have ht : 𝟙 F.toBun ≫ F'.hom E' m = F.hom E' n' :=
      (Category.id_comp _).trans (F'.hom_restrictHom E' (F.hom E' n') (F.frame_hom E' n'))
    have h3 : value φ (moveHom n' (map_comp_loop h hi')) (dualVector K) =
        value φ (moveHom m (map_comp_loop h hi')) (dualVector K) :=
      hφ.value_eq F F' E' ht hi' hi' (Category.comp_id _) (fun a => rfl) fun a => rfl
    have h4 : value φ (moveHom n (map_comp_loop h hi)) D =
        value φ (moveHom n' (map_comp_loop h hi')) (dualVector K) := by
      refine Glueing.value_eq φ (m := moveHom (Q.toPush δ) ?_) ?_ hδ'
      · show C.meet.map δ.op ≫ C.meet.map i.op ≫ h = C.meet.map (toDualNumbers K).op ≫ h
        rw [← hiδ, op_comp, Functor.map_comp, Category.assoc]
      · exact (moveHom_comp _ _ _ _).trans (moveHom_congr hn' _)
    exact h1.trans (h2.trans (h3.symm.trans h4.symm))
  · obtain ⟨s, hs, hsp, w, rfl⟩ := hf
    let F := Glueing.ofFrame b s hs
    let m : OffPoint.ofFrame b s hs ⟶ P := F.restrictHom E' p hsp
    let i₀ : P.algebra ⟶ b.algebra := CommAlgCat.ofHom i
    have h0 : value φ' m D = value φ (moveHom m (map_comp_loop h (sec hi))) D :=
      H m i₀ (sec hi) D hD
    have hp : F.hom E' m = p := F.hom_restrictHom E' p hsp
    have h1 : φ'.toFun p D = φ'.toFun (F.hom E' m) D :=
      φ'.toFun_eq (m := 𝟙 b) ((Category.id_comp _).trans hp) fun a => rfl
    exact h1.trans ((toFun_hom φ' F m D).trans h0)

end Glueing

end ClassicalLanglands

end
