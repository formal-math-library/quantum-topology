import Canon.Lemmas.MainEquivalence.Uniformisation.Transport

/-!
# The values of covectors on loops

The value of a covector of a glued bundle on a loop over the dual numbers that is trivial at the
point is additive and linear in the loop and vanishes on the loops of the disc.  If the covector
comes from one of the bundle before the change by a loop, the values are related by conjugation.

## Main results

* `ClassicalLanglands.Glueing.loopValue_mul`, `ClassicalLanglands.Glueing.loopValue_map`
* `ClassicalLanglands.Glueing.loopValue_toDisc`
* `ClassicalLanglands.Glueing.Agree.loopValue_eq`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open scoped MonObj

namespace ClassicalLanglands

namespace OffPoint

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : DiscCover X}

/-- A map of the dual numbers changes the constant deformation by an isomorphism. -/
def constantMap (P : OffPoint G C) (s : dualNumbers P.algebra ⟶ dualNumbers P.algebra)
    (hs : toDualNumbers P.algebra ≫ s = toDualNumbers P.algebra) :
    P.push (toDualNumbers P.algebra) ⟶ P.push (toDualNumbers P.algebra) :=
  factor (P.toPush _) (P.toPush _) s hs.symm

theorem constantMap_ofConstant (P : OffPoint G C)
    (s : dualNumbers P.algebra ⟶ dualNumbers P.algebra)
    (hs : toDualNumbers P.algebra ≫ s = toDualNumbers P.algebra)
    (hs' : s ≫ ofDualNumbers P.algebra = ofDualNumbers P.algebra) :
    P.constantMap s hs ≫ P.ofConstant = P.ofConstant :=
  hom_ext_of_factor (P.toPush _) hs' ((comp_factor_assoc _ _ _ _ _).trans rfl)

/-- Moving by a product of loops is moving twice. -/
def moveMul (P : OffPoint G C) (g h : C.meet.obj (op P.algebra) ⟶ G) :
    P.move (g * h) ⟶ (P.move g).move h where
  map := 𝟙 P.algebra
  torsor := .idMap P.torsor (by simp)
  point := by
    show (lift (lift P.point g ≫ P.torsor.act) h ≫ P.torsor.act) ≫ 𝟙 _ =
      C.meet.map (𝟙 P.algebra).op ≫ lift P.point (g * h) ≫ P.torsor.act
    rw [op_id, C.meet.map_id, Category.id_comp, Category.comp_id]
    exact (P.torsor.action.act_mul _ _ _).symm

theorem moveMul_comp {P Q : OffPoint G C} (m : P ⟶ Q) {g h : C.meet.obj (op P.algebra) ⟶ G}
    (wg : C.meet.map m.map.op ≫ g = 1) (wh : C.meet.map m.map.op ≫ h = 1)
    (w : C.meet.map m.map.op ≫ (g * h) = 1) :
    P.moveMul g h ≫ moveTo (moveTo m wg) wh = moveTo m w :=
  Hom.ext (Category.id_comp _) (Category.comp_id _)

end OffPoint

/-- The dual numbers are the expansion along their derivation. -/
theorem DiscFamily.map_expansionAlong_comp {k : Type u} [Field k]
    {X G : Over (Spec (CommRingCat.of k))} {C : DiscCover X} {K : CommAlgCat.{u} k}
    (g : C.meet.obj (op (dualNumbers K)) ⟶ G) :
    C.meet.map (CommAlgCat.ofHom (expansionAlong (ofDualNumbers K).hom (dualVector K))).op ≫ g =
      g := by
  have : CommAlgCat.ofHom (expansionAlong (ofDualNumbers K).hom (dualVector K)) =
      𝟙 (dualNumbers K) := CommAlgCat.hom_ext (AlgHom.ext fun a => TrivSqZeroExt.ext
        (fst_expansionAlong _ _ a) (snd_expansionAlong _ _ a))
  exact (congrArg (fun z => C.meet.map z.op ≫ g) this).trans (by
    rw [op_id, C.meet.map_id, Category.id_comp])

namespace Glueing

open OffPoint

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : DiscCover X}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [QuasiCompact X.hom] {P Q : OffPoint (LanglandsStatement.hopfGroup k H) C} {E : Glueing P}
  (φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun)

/-- Covectors vanish on constant deformations. -/
theorem value_eq_zero {m : Q ⟶ P} {u : Q ⟶ Q} (hu : u ≫ m = m) {D : tangentVectors m.map.hom}
    (hD : ∀ a, (D : Q.algebra →ₗ[k] P.algebra) (u.map.hom a) = 0) : value φ m D = 0 :=
  (value_eq φ hu (D := 0) fun a => (hD a).symm).symm.trans (map_zero _)

theorem loopValue_congr {g g' : C.meet.obj (op (dualNumbers P.algebra)) ⟶
      LanglandsStatement.hopfGroup k H} (h : g = g')
    (w : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1)
    (w' : C.meet.map (ofDualNumbers P.algebra).op ≫ g' = 1) :
    loopValue φ g w = loopValue φ g' w' := by
  subst h
  rfl

/-- **The value is additive in the loop.** -/
theorem loopValue_mul {g h : C.meet.obj (op (dualNumbers P.algebra)) ⟶
      LanglandsStatement.hopfGroup k H} (wg : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1)
    (wh : C.meet.map (ofDualNumbers P.algebra).op ≫ h = 1)
    (w : C.meet.map (ofDualNumbers P.algebra).op ≫ (g * h) = 1) :
    loopValue φ (g * h) w = loopValue φ g wg + loopValue φ h wh := by
  let n := moveTo P.ofConstant wg
  have he : C.meet.map (CommAlgCat.ofHom (expansionAlong n.map.hom (dualVector P.algebra))).op ≫ h =
      h := DiscFamily.map_expansionAlong_comp h
  have h1 : loopValue φ (g * h) w = value φ (moveTo n wh) (dualVector P.algebra) :=
    value_eq φ (moveMul_comp P.ofConstant wg wh w) fun a => rfl
  have h2 := value_moveTo φ n wh (dualVector P.algebra) ((congrArg (_ ≫ ·) he).trans wh)
  exact h1.trans (h2.trans (congrArg (_ + ·) (loopValue_congr φ he _ wh)))

/-- **The value is linear in the loop.** -/
theorem loopValue_map {c : P.algebra} {s : dualNumbers P.algebra ⟶ dualNumbers P.algebra}
    (hs : toDualNumbers P.algebra ≫ s = toDualNumbers P.algebra)
    (hs' : s ≫ ofDualNumbers P.algebra = ofDualNumbers P.algebra)
    (ha : ∀ z : DualNumber P.algebra, (s.hom z : DualNumber P.algebra).snd = c * z.snd)
    {g h : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H}
    (hg : C.meet.map s.op ≫ g = h) (wg : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1)
    (wh : C.meet.map (ofDualNumbers P.algebra).op ≫ h = 1) :
    loopValue φ h wh = c * loopValue φ g wg := by
  have h1 : moveHom (P.constantMap s hs) hg ≫ moveTo P.ofConstant wh = moveTo P.ofConstant wg :=
    (moveHom_comp_moveTo _ _ _ _).trans (moveTo_congr (P.constantMap_ofConstant s hs hs') _)
  have h2 : value φ (moveTo P.ofConstant wg) (c • dualVector P.algebra) =
      value φ (moveTo P.ofConstant wh) (dualVector P.algebra) :=
    value_eq φ h1 fun z => (ha z).symm
  exact h2.symm.trans (map_smul (value φ (moveTo P.ofConstant wg)) c _)

/-- Covectors vanish on the constant deformation. -/
theorem value_ofConstant : value φ P.ofConstant (dualVector P.algebra) = 0 :=
  value_eq_zero φ (P.constantMap_ofConstant (ofDualNumbers P.algebra ≫ toDualNumbers P.algebra)
    rfl rfl) fun _ => rfl

/-- **Covectors vanish on loops of the disc**, which only change the section there. -/
theorem loopValue_toDisc
    {d : C.disc.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H}
    {g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H}
    (hg : C.toDisc.app (op (dualNumbers P.algebra)) ≫ d = g)
    (w : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1) : loopValue φ g w = 0 := by
  subst hg
  let F := (nonempty (P.push (toDualNumbers P.algebra))).some
  have h1 : (F.reframe d rfl).hom E (moveTo P.ofConstant w) = F.hom E P.ofConstant :=
    (eq_hom (E := F.reframe d rfl) (m := moveTo P.ofConstant w) rfl (F.off_hom E P.ofConstant)).symm
  have h2 : φ.toFun ((F.reframe d rfl).hom E (moveTo P.ofConstant w)) (dualVector P.algebra) =
      φ.toFun (F.hom E P.ofConstant) (dualVector P.algebra) :=
    φ.toFun_eq (m := 𝟙 F.toBun) ((Category.id_comp _).trans h1.symm) fun a => rfl
  exact ((toFun_hom φ (F.reframe d rfl) _ _).symm.trans h2).trans
    ((toFun_hom φ F _ _).trans (value_ofConstant φ))

section Agree

variable {h : C.meet.obj (op P.algebra) ⟶ LanglandsStatement.hopfGroup k H} {E : Glueing (P.move h)}
  {φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun} {E' : Glueing P}
  {φ' : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E'.toBun}

/-- **The change by a loop conjugates the loops.** -/
theorem Agree.loopValue_eq (hA : Agree φ E' φ')
    {g : C.meet.obj (op (dualNumbers P.algebra)) ⟶ LanglandsStatement.hopfGroup k H}
    (wg : C.meet.map (ofDualNumbers P.algebra).op ≫ g = 1)
    (w : C.meet.map (ofDualNumbers P.algebra).op ≫
      ((C.meet.map (toDualNumbers P.algebra).op ≫ h)⁻¹ * g *
        (C.meet.map (toDualNumbers P.algebra).op ≫ h)) = 1) :
    loopValue φ' g wg = loopValue φ _ w := by
  let K := P.algebra
  let h' := C.meet.map (toDualNumbers K).op ≫ h
  let c := P.ofConstant
  have hh : C.meet.map c.map.op ≫ h' = h := map_comp_loop (n := c) h rfl
  have a1 : loopValue φ' g wg = value φ (moveHom (moveTo c wg) hh) (dualVector K) :=
    hA (moveTo c wg) (toDualNumbers K) rfl (dualVector K) fun a => rfl
  have a2 : value φ (moveHom (moveTo c wg) hh) (dualVector K) =
      value φ (moveTo (moveHom c hh) w) (dualVector K) :=
    Glueing.value_eq φ (moveConj_comp c wg hh w) fun a => rfl
  let n : (P.push (toDualNumbers K)).move h' ⟶ P.move h := moveHom c hh
  have he : C.meet.map (CommAlgCat.ofHom (expansionAlong n.map.hom (dualVector K))).op ≫
      (h'⁻¹ * g * h') = h'⁻¹ * g * h' := DiscFamily.map_expansionAlong_comp _
  have a3 := value_moveTo φ n w (dualVector K) ((congrArg (_ ≫ ·) he).trans w)
  have hu : C.meet.map (ofDualNumbers K ≫ toDualNumbers K).op ≫ h' = h' := by
    show _ ≫ C.meet.map (toDualNumbers K).op ≫ h = C.meet.map (toDualNumbers K).op ≫ h
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp]
    rfl
  have a4 : value φ n (dualVector K) = 0 :=
    value_eq_zero φ (u := moveHom (P.constantMap (ofDualNumbers K ≫ toDualNumbers K) rfl) hu)
      ((moveHom_comp _ _ _ _).trans (moveHom_congr (P.constantMap_ofConstant _ rfl rfl) _))
      fun a => rfl
  exact a1.trans (a2.trans (a3.trans ((congrArg₂ (· + ·) a4 (loopValue_congr φ he _ w)).trans
    (zero_add _))))

end Agree

/-- A covector agrees with itself when only the section on the disc changes. -/
theorem agree_reframe {E : Glueing P}
    (φ : Covector (X := bunStack X (LanglandsStatement.hopfGroup k H)) E.toBun)
    {d : C.disc.obj (op P.algebra) ⟶ LanglandsStatement.hopfGroup k H}
    {h : C.meet.obj (op P.algebra) ⟶ LanglandsStatement.hopfGroup k H}
    (hd : C.toDisc.app (op P.algebra) ≫ d = h) : Agree (E := E.reframe d hd) φ E φ := by
  intro Q n i hi D _
  let F := (nonempty Q).some
  let F' := F.reframe (C.disc.map i.op ≫ d) (by
    rw [← hd, reassoc_of% C.toDisc.naturality i.op] : _ = C.meet.map i.op ≫ h)
  have h1 : F'.hom (E.reframe d hd) (moveHom n (map_comp_loop h hi)) = F.hom E n :=
    (eq_hom (E := F') (F := E.reframe d hd) (m := moveHom n (map_comp_loop h hi)) rfl
      (F.off_hom E n)).symm
  have h2 : φ.toFun (F.hom E n) D =
      φ.toFun (F'.hom (E.reframe d hd) (moveHom n (map_comp_loop h hi))) D :=
    φ.toFun_eq (m := 𝟙 F.toBun) ((Category.id_comp _).trans h1) fun _ => rfl
  have h3 := toFun_hom (E := E.reframe d hd) φ F' (moveHom n (map_comp_loop h hi)) D
  have h0 := toFun_hom φ F n D
  exact h0.symm.trans (h2.trans h3)

end Glueing

end ClassicalLanglands

end
