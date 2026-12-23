import Canon.Lemmas.MainEquivalence.Uniformisation.LoopForm

/-!
# Variations of loops

A loop changes a bundle on a curve with a section on the disc into another bundle.  When the loop
varies to first order, and the bundle does not, the values of covectors are those of their linear
form at the variation of the loop, up to arcs.

## Main results

* `ClassicalLanglands.Glueing.value_moveHom_moveMul`: the values.
* `ClassicalLanglands.Glueing.exists_hom_of_comp`: maps of bundles changed by loops, and the values
  of covectors along them.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite HopfAlgebra LanglandsStatement
open DerivedGeometry (tangentVectors expansionAlong)
open DerivedGeometry.ClassicalPrestack
open LaurentSeries (mapCoeffAlgHom)
open scoped MonObj LaurentSeries

namespace ClassicalLanglands

/-- The expansion along a derivation. -/
theorem exists_expansion {k : Type u} [Field k] {A K : CommAlgCat.{u} k} {f κ : A ⟶ K}
    (D : tangentVectors f.hom) (hf : f = κ) : ∃ δ : A ⟶ dualNumbers K,
      δ ≫ ofDualNumbers K = κ ∧ ∀ a, (δ.hom a : DualNumber K).snd = D.1 a :=
  ⟨CommAlgCat.ofHom (expansionAlong f.hom D), hf ▸ CommAlgCat.hom_ext (AlgHom.ext
    (DerivedGeometry.fst_expansionAlong f.hom D)), DerivedGeometry.snd_expansionAlong f.hom D⟩

/-- Variations that are constant on the base. -/
theorem OffPoint.exists_comp_ofConstant {k : Type u} [Field k]
    {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X} {P Q N : OffPoint G C}
    (m : P ⟶ Q) (n : P ⟶ N) {κ : Q.algebra ⟶ N.algebra} (hκ : n.map = m.map ≫ κ)
    {δ : Q.algebra ⟶ dualNumbers N.algebra} (h : n.map ≫ toDualNumbers N.algebra = m.map ≫ δ)
    (h' : δ ≫ ofDualNumbers N.algebra = κ) : ∃ q : Q ⟶ N.push (toDualNumbers N.algebra),
      q.map = δ ∧ q ≫ N.ofConstant = factor m n κ hκ :=
  ⟨factor m (n ≫ N.toPush _) δ h, rfl, hom_ext_of_factor m h' (by
    rw [comp_factor]
    exact (comp_factor_assoc _ _ _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (n ≫ ·) N.toPush_ofConstant).trans (Category.comp_id n))))⟩

namespace Glueing

open OffPoint

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [QuasiCompact X.hom]
  {P N : OffPoint (hopfGroup k H) C} {l : C.meet.obj (op P.algebra) ⟶ hopfGroup k H}
  {y e : C.meet.obj (op N.algebra) ⟶ hopfGroup k H}

/-- **The values along a map of bundles changed by loops**, if the bundle off the point does not
vary to first order: the value of the variation of the loop. -/
theorem value_moveHom_moveMul (q : P ⟶ N.push (toDualNumbers N.algebra))
    {u : C.meet.obj (op (dualNumbers N.algebra)) ⟶ hopfGroup k H}
    (hu : C.meet.map q.map.op ≫ l = (C.meet.map (toDualNumbers N.algebra).op ≫ (y * e)) * u)
    (w : C.meet.map (ofDualNumbers N.algebra).op ≫ u = 1)
    (hy : C.meet.map (q ≫ N.ofConstant).map.op ≫ l = y * e) {E : Glueing ((N.move y).move e)}
    (φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun)
    {D : tangentVectors (moveHom (q ≫ N.ofConstant) hy ≫ N.moveMul y e).map.hom}
    (hD : ∀ a, (D : P.algebra →ₗ[k] N.algebra) a = (q.map.hom a : DualNumber N.algebra).snd) :
    value φ (moveHom (q ≫ N.ofConstant) hy ≫ N.moveMul y e) D = loopValue φ u w := by
  have hh : C.meet.map N.ofConstant.map.op ≫ C.meet.map (toDualNumbers N.algebra).op ≫ (y * e) =
      y * e := map_comp_loop (n := N.ofConstant) (y * e) rfl
  let c := moveHom N.ofConstant hh ≫ N.moveMul y e
  let j := moveHom q hu ≫ moveMul (N.push (toDualNumbers N.algebra)) _ u
  have hw : C.meet.map c.map.op ≫ u = 1 := w
  have hj : j ≫ moveTo c hw = moveHom (q ≫ N.ofConstant) hy ≫ N.moveMul y e :=
    Hom.ext rfl (by
      change (𝟙 _ ≫ N.ofConstant.torsor.hom) ≫ 𝟙 _ ≫ q.torsor.hom =
        𝟙 _ ≫ N.ofConstant.torsor.hom ≫ q.torsor.hom
      simp only [Category.id_comp])
  have he : C.meet.map (CommAlgCat.ofHom (expansionAlong c.map.hom (dualVector N.algebra))).op ≫ u =
      u := DiscFamily.map_expansionAlong_comp u
  -- the constant variation has the value zero
  let v := N.constantMap (ofDualNumbers N.algebra ≫ toDualNumbers N.algebra) rfl
  have hv : v ≫ N.ofConstant = N.ofConstant := N.constantMap_ofConstant _ rfl rfl
  have hv' : C.meet.map v.map.op ≫ C.meet.map (toDualNumbers N.algebra).op ≫ (y * e) =
      C.meet.map (toDualNumbers N.algebra).op ≫ (y * e) := by
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  have h₀ : value φ c (dualVector N.algebra) = 0 := value_eq_zero φ (u := moveHom v hv')
    (Hom.ext (congrArg (·.map) hv) (congrArg (𝟙 _ ≫ ·.torsor.hom) hv)) fun _ => rfl
  have h₁ : value φ (moveHom (q ≫ N.ofConstant) hy ≫ N.moveMul y e) D =
      value φ (moveTo c hw) (dualVector N.algebra) := value_eq φ hj hD
  rw [h₁, value_moveTo φ c hw (dualVector N.algebra) ((congrArg (_ ≫ ·) he).trans w), h₀, zero_add]
  exact loopValue_congr φ he _ w

/-- A map of bundles changed by loops, and the values of covectors along it. -/
theorem exists_hom_loopValue {q₀ : P ⟶ N} (hq₀ : C.meet.map q₀.map.op ≫ l = y * e)
    (F : Glueing (P.move l)) (E : Glueing ((N.move y).move e)) :
    ∃ t : F.toBun ⟶ E.toBun, t.map = q₀.map ∧
      ∀ (φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun)
        (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map t).hom)
        (q : P ⟶ N.push (toDualNumbers N.algebra)) (_ : q ≫ N.ofConstant = q₀)
        (u : C.meet.obj (op (dualNumbers N.algebra)) ⟶ hopfGroup k H)
        (_ : C.meet.map q.map.op ≫ l = (C.meet.map (toDualNumbers N.algebra).op ≫ (y * e)) * u)
        (w : C.meet.map (ofDualNumbers N.algebra).op ≫ u = 1)
        (_ : ∀ a : P.algebra, D.1 a = (q.map.hom a : DualNumber N.algebra).snd),
          φ.toFun t D = loopValue φ u w := by
  refine ⟨F.hom E (moveHom q₀ hq₀ ≫ N.moveMul y e), Category.comp_id q₀.map, ?_⟩
  rintro φ D q rfl u hu w hD
  exact (toFun_hom φ F _ _).trans (value_moveHom_moveMul q hu w hq₀ φ hD)

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
  {P N Q : OffPoint (hopfGroup k H) (pointCover ht)}

/-- A bundle with its section on the disc moved by an arc, and covectors there. -/
theorem exists_moveArc (E : Glueing P) (a : ArcGroup k H P.algebra) :
    ∃ (F : Glueing (P.move (loopSection k H P.algebra (ArcGroup.toLoopGroup k H P.algebra a))))
      (i : F.toBun ⟶ E.toBun), i.map = 𝟙 P.algebra ∧
      ∀ φ : Covector (X := bunStack X (hopfGroup k H)) E.toBun,
        ∃ φ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun,
          (∀ v, F.loopForm φ' v =
            E.loopForm φ (tangentAdjoint (ArcGroup.toLoopGroup k H P.algebra a) v)) ∧
          ∀ (Z : BunPoint X (hopfGroup k H)) (t : Z ⟶ F.toBun)
            (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map (t ≫ i)).hom),
              ∃ D' : tangentVectors ((bunStack X (hopfGroup k H)).p.map t).hom,
                (∀ z, D'.1 z = D.1 z) ∧ φ.toFun (t ≫ i) D = φ'.toFun t D' :=
  ⟨E.moveArc a, 𝟙 E.toBun, rfl, fun φ => ⟨φ, loopForm_moveArc φ a, fun Z t D =>
    ⟨⟨D.1, (congrArg (fun u : Z ⟶ E.toBun => tangentVectors ((bunStack X (hopfGroup k H)).p.map
      u).hom) (Category.comp_id t)).le D.2⟩, fun _ => rfl, φ.toFun_eq (m := 𝟙 Z)
        ((Category.id_comp t).trans (Category.comp_id t).symm) fun _ => rfl⟩⟩⟩

/-- A map of bundles changed by loops, and the values of the linear forms of covectors along it. -/
theorem exists_hom_loopForm {q₀ : P ⟶ N} {l : LoopGroup k H P.algebra} {y : LoopGroup k H N.algebra}
    {e : ArcGroup k H N.algebra} (hy : pointsMap k H (mapCoeffAlgHom q₀.map.hom) l =
      y * ArcGroup.toLoopGroup k H N.algebra e) (F : Glueing (P.move (loopSection k H P.algebra l)))
    (M : Glueing (N.move (loopSection k H N.algebra y))) :
    ∃ t : F.toBun ⟶ M.toBun, t.map = q₀.map ∧
      ∀ (φ : Covector (X := bunStack X (hopfGroup k H)) M.toBun)
        (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map t).hom)
        (q : P ⟶ N.push (toDualNumbers N.algebra)) (_ : q ≫ N.ofConstant = q₀)
        (w : tangentSpace k H N.algebra⸨X⸩) (b : ArcGroup k H (dualNumbers N.algebra))
        (_ : pointsMap k H (mapCoeffAlgHom q.map.hom) l =
          pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom)
            (y * ArcGroup.toLoopGroup k H N.algebra e) *
              (tangentLoop w * ArcGroup.toLoopGroup k H (dualNumbers N.algebra) b))
        (_ : ∀ a : P.algebra, D.1 a = (q.map.hom a : DualNumber N.algebra).snd),
          φ.toFun t D = M.loopForm φ (tangentAdjoint (ArcGroup.toLoopGroup k H N.algebra e) w) := by
  have h₀ : (pointCover ht).meet.map q₀.map.op ≫ loopSection k H P.algebra l =
      loopSection k H N.algebra y *
        loopSection k H N.algebra (ArcGroup.toLoopGroup k H N.algebra e) :=
    (puncturedDiscOverMap_loopSection k H q₀.map _).trans
      ((congrArg (loopSection k H N.algebra) hy).trans (loopSection_mul k H N.algebra _ _))
  obtain ⟨E, i, hi, hE⟩ := exists_moveArc M e
  obtain ⟨t, ht', h⟩ := exists_hom_loopValue h₀ F E
  refine ⟨t ≫ i, (congrArg₂ (· ≫ ·) ht' hi).trans (Category.comp_id _),
    fun φ D q hq w b hb hD => ?_⟩
  obtain ⟨φ', hφ, hφ'⟩ := hE φ
  obtain ⟨D', hD', hv⟩ := hφ' _ t D
  let p := ofDualNumbers N.algebra
  let b' := ArcGroup.toLoopGroup k H (dualNumbers N.algebra) b
  have hb' : pointsMap k H (mapCoeffAlgHom p.hom) b' = 1 := by
    have h1 : pointsMap k H (mapCoeffAlgHom p.hom) (pointsMap k H (mapCoeffAlgHom q.map.hom) l) =
        y * ArcGroup.toLoopGroup k H N.algebra e := by
      rw [← hy, ← hq]
      rfl
    have h2 (z : LoopGroup k H N.algebra) : pointsMap k H (mapCoeffAlgHom p.hom)
        (pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom) z) = z :=
      Points.toAlgHom_injective (AlgHom.ext fun _ => HahnSeries.ext rfl)
    rw [hb, map_mul, h2, map_mul, map_tangentLoop, one_mul] at h1
    exact mul_eq_left.1 h1
  have hs (z : LoopGroup k H (dualNumbers N.algebra))
      (hz : pointsMap k H (mapCoeffAlgHom p.hom) z = 1) :
      (pointCover ht).meet.map p.op ≫ loopSection k H (dualNumbers N.algebra) z = 1 :=
    (puncturedDiscOverMap_loopSection k H p _).trans ((congrArg _ hz).trans algHomEquivSpec_one)
  have hm := loopSection_mul k H (dualNumbers N.algebra) (tangentLoop w) b'
  have hw := hs _ (by rw [map_mul, map_tangentLoop, hb', one_mul] :
    pointsMap k H (mapCoeffAlgHom p.hom) (tangentLoop w * b') = 1)
  refine hv.trans ((h φ' D' q hq _ ?_ hw fun a => (hD' a).trans (hD a)).trans ?_)
  · refine (puncturedDiscOverMap_loopSection k H q.map _).trans ((congrArg _ hb).trans
      ((loopSection_mul k H _ _ _).trans (congrArg (· * _) ?_)))
    exact (puncturedDiscOverMap_loopSection k H (toDualNumbers N.algebra) _).symm.trans
      (congrArg (puncturedDiscOverMap (toDualNumbers N.algebra) ≫ ·) (loopSection_mul k H _ _ _))
  · refine (loopValue_congr φ' hm hw (hm ▸ hw)).trans
      ((loopValue_mul φ' (map_loopSection_tangentLoop w) (hs _ hb') _).trans ?_)
    exact (congrArg₂ (· + ·) (hφ w) (loopValue_toDisc φ'
      (loopSection_toLoopGroup k H _ b).symm _)).trans (add_zero _)

/-- **Maps of bundles changed by loops**, and the values of covectors along them, at variations that
are constant on the base. -/
theorem exists_hom_of_comp (m : Q ⟶ P) (n : Q ⟶ N) {κ : P.algebra ⟶ N.algebra}
    (hκ : n.map = m.map ≫ κ) {l : LoopGroup k H P.algebra} {y : LoopGroup k H N.algebra}
    {e : ArcGroup k H N.algebra}
    (hy : pointsMap k H (mapCoeffAlgHom κ.hom) l = y * ArcGroup.toLoopGroup k H N.algebra e)
    (F : Glueing (P.move (loopSection k H P.algebra l)))
    (M : Glueing (N.move (loopSection k H N.algebra y))) :
    ∃ t : F.toBun ⟶ M.toBun, t.map = κ ∧
      ∀ (φ : Covector (X := bunStack X (hopfGroup k H)) M.toBun)
        (D : tangentVectors ((bunStack X (hopfGroup k H)).p.map t).hom)
        (δ : P.algebra ⟶ dualNumbers N.algebra)
        (_ : n.map ≫ toDualNumbers N.algebra = m.map ≫ δ) (_ : δ ≫ ofDualNumbers N.algebra = κ)
        (_ : ∀ a : P.algebra, (δ.hom a : DualNumber N.algebra).snd = D.1 a)
        (w : tangentSpace k H N.algebra⸨X⸩) (b : ArcGroup k H (dualNumbers N.algebra))
        (_ : pointsMap k H (mapCoeffAlgHom δ.hom) l =
          pointsMap k H (mapCoeffAlgHom (toDualNumbers N.algebra).hom)
            (y * ArcGroup.toLoopGroup k H N.algebra e) *
              (tangentLoop w * ArcGroup.toLoopGroup k H (dualNumbers N.algebra) b)),
          φ.toFun t D = M.loopForm φ (tangentAdjoint (ArcGroup.toLoopGroup k H N.algebra e) w) := by
  obtain ⟨t, ht', h⟩ := exists_hom_loopForm (q₀ := factor m n κ hκ) hy F M
  refine ⟨t, ht', fun φ D δ hδ hδ' hD w b hb => ?_⟩
  obtain ⟨q, rfl, hq⟩ := exists_comp_ofConstant m n hκ hδ hδ'
  exact h φ D q hq w b hb fun a => (hD a).symm

end Glueing

end ClassicalLanglands

end
