import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.DerivedPart
import Canon.Lemmas.ClassicalLanglands.SixOperations.RelativeDeRhamTopSection

/-!
# The top cohomology bimodule of a bimodule presented by pullbacks, near a point

Let `T` be presented on `U` by a section `e` and pullbacks of commuting sections, regular on the
right, and let `T'` have a section over `U` which generates it from the right over `f⁻¹R`, whose
annihilator on germs is the right ideal of the pullbacks, and which every section of `R'` moves
near each point by a section commuting with them that moves `e` likewise. Then on an open `D` the
bimodule `T'` is isomorphic over `U` to the top cohomology of the homomorphisms out of `T`.

## Main results

* `SheafRightQuotient.nonempty_isoOn_topBimodule`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Opposite ComplexShape SheafOfModules

namespace SatakePackage.ClassicalLanglands.SixOperations.SheafRightQuotient

open _root_.ClassicalLanglands _root_.ClassicalLanglands.SixOperations.SheafRightQuotient

open RelativeBimodule

open ClassicalLanglands.DerivedTensor (moduleGerm)

variable {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (D : Opens X) {T' : RelativeBimodule (𝟙 X) S.obj R.obj} {U : Opens X} {e' : T'.carrier.obj (op U)}

/-- Generation from the right restricts. -/
theorem isRightGeneratedBy_restrictOpen (h : T'.IsRightGeneratedBy e') :
    (T'.restrictSheafOpen (id_comp_inclusion' D)).IsRightGeneratedBy (U := traceOpen D U)
      (T'.res (homOfLE (openImage_obj_map_le D U)) e') := fun W hW t y hy => by
  let t' : T'.carrier.obj (op ((openImage D).obj W)) := t
  obtain ⟨W', h', hyW', r, hr⟩ := h ((openImage_le_iff D).2 hW) t' y.1 ⟨y, hy, rfl⟩
  obtain ⟨-, hle⟩ := exists_trace_eq D h'
  refine ⟨traceOpen D W', hle, hyW', resRing R (openImage_obj_map_le D W') r, ?_⟩
  have hr' := congrArg (T'.res (homOfLE (openImage_obj_map_le D W'))) hr
  rw [res_rightMul, ← res_comp, ← res_comp] at hr'
  refine Eq.trans ?_ hr'
  exact congrArg (fun z : T'.carrier.obj (op ((openImage D).obj (traceOpen D W'))) =>
      T'.rightMul (resRing R (openImage_obj_map_le D W') r) z) (T'.res_comp _ _ e').symm

/-- A germ of a restricted bimodule vanishes when it does in `X`. -/
theorem moduleGerm_restrictOpen_eq_zero_iff
    (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf)
    {W : Opens ((Opens.toTopCat X).obj D)} {y : (Opens.toTopCat X).obj D} (hy : y ∈ W)
    (t : T'.carrier.obj (op ((openImage D).obj W))) :
    moduleGerm (T'.restrictSheafOpen (id_comp_inclusion' D)).carrier W y hy t = 0 ↔
      moduleGerm T'.carrier ((openImage D).obj W) y.1 ⟨y, hy, rfl⟩ t = 0 := by
  let N : SheafOfModules.{u} S := ⟨T'.carrier, hT'⟩
  have h := restrictStalkHom_germ D N y hy t
  exact ⟨fun h₀ => h.symm.trans ((congrArg _ h₀).trans (map_zero _)),
    fun h₀ => (bijective_restrictStalkHom D N y).1 ((h.trans h₀).trans (map_zero _).symm)⟩

/-- The top cohomology bimodule near a point, for any bimodule `B` with a section that has the
properties of the generator of the top cohomology. -/
private theorem nonempty_isoOn_restrictOpen {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {T : RelativeBimodule (𝟙 X) R.obj S.obj} {T' : RelativeBimodule (𝟙 X) S.obj R.obj} {d : ℕ}
    {a : Fin d → R.obj.obj (op U)} {e : T.carrier.obj (op U)} {e' : T'.carrier.obj (op U)}
    (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf) (hgen : T'.IsRightGeneratedBy e')
    (hann : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (r : R.obj.obj (op W)) (y : X) (hy : y ∈ W),
      moduleGerm T'.carrier W y hy (T'.rightMul r (T'.res (homOfLE hW) e')) = 0 ↔
        stalkGerm (SheafOfModules.unit R) W y hy r ∈ ⨆ l : {l : Fin d // l.1 < d},
          (stalkSMul R a (hW hy) (SheafOfModules.unit R) l).range)
    (hleft : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (s : S.obj.obj (op W)), ∀ y ∈ W,
      ∃ (W' : Opens X) (h : W' ≤ W), y ∈ W' ∧ ∃ c : R.obj.obj (op W'),
        (∀ l, Commute c (resElts R a (h.trans hW) l)) ∧
        T.rightMul (resRing S h s) (T.res (homOfLE (h.trans hW)) e) =
            c • T.res (homOfLE (h.trans hW)) e ∧
          resRing S h s • T'.res (homOfLE (h.trans hW)) e' =
            T'.rightMul c (T'.res (homOfLE (h.trans hW)) e'))
    {P : RelativeBimodule (𝟙 ((Opens.toTopCat X).obj D)) (restrictSheafRing D R).obj
      (restrictSheafRing D S).obj} (hP : P = T.restrictSheafOpen (id_comp_inclusion' D))
    {p : P.carrier.obj (op (traceOpen D U))}
    (hp : HEq p (T.res (homOfLE (openImage_obj_map_le D U)) e))
    {B : RelativeBimodule (𝟙 ((Opens.toTopCat X).obj D)) (restrictSheafRing D S).obj
      (restrictSheafRing D R).obj}
    (hB : TopCat.Presheaf.IsSheaf B.carrier.presheaf)
    (h : ∃ v : B.carrier.obj (op (traceOpen D U)), B.IsRightGeneratedBy v ∧
      (∀ ⦃W : Opens ((Opens.toTopCat X).obj D)⦄ (hW : W ≤ traceOpen D U)
        (r : (restrictSheafRing D R).obj.obj (op W)) (y : (Opens.toTopCat X).obj D) (hy : y ∈ W),
        moduleGerm B.carrier W y hy (B.rightMul r (B.res (homOfLE hW) v)) = 0 ↔
          stalkGerm (SheafOfModules.unit (restrictSheafRing D R)) W y hy r ∈
            ⨆ l : {l : Fin d // l.1 < d}, (stalkSMul (restrictSheafRing D R) (restrictElts D a)
              (hW hy) (SheafOfModules.unit (restrictSheafRing D R)) l).range) ∧
      (∀ ⦃W : Opens ((Opens.toTopCat X).obj D)⦄ (hW : W ≤ traceOpen D U)
        (s : (restrictSheafRing D S).obj.obj (op W)) (b : (restrictSheafRing D R).obj.obj (op W)),
        (∀ l, Commute b (resElts (restrictSheafRing D R) (restrictElts D a) hW l)) →
        P.rightMul s (P.res (homOfLE hW) p) = b • P.res (homOfLE hW) p →
        s • B.res (homOfLE hW) v = B.rightMul b (B.res (homOfLE hW) v))) :
    Nonempty (IsoOn B (T'.restrictSheafOpen (id_comp_inclusion' D)) (traceOpen D U)) := by
  subst hP
  obtain rfl := eq_of_heq hp
  let hle := openImage_obj_map_le D U
  obtain ⟨v, hgv, hav, hlv⟩ := h
  refine nonempty_isoOn_of_rightGenerated (e₁ := v) (e₂ := T'.res (homOfLE hle) e') hB
    ((restrictModules D S).obj ⟨T'.carrier, hT'⟩).isSheaf
    (fun W hW r y hy => ?_) hgv (isRightGeneratedBy_restrictOpen D hgen) (fun W hW s y hy => ?_)
  · let r' : R.obj.obj (op ((openImage D).obj W)) := r
    have hW' := (openImage_le_iff D).2 hW
    refine (hav hW r y hy).trans (Iff.trans ?_ (Iff.trans (hann hW' r' y.1 ⟨y, hy, rfl⟩).symm
      (Iff.trans ?_ (moduleGerm_restrictOpen_eq_zero_iff D hT' hy _).symm)))
    · let N := SheafOfModules.unit R
      rw [← map_iSup_range_restrictElts D N (hW hy) d]
      refine Iff.trans ?_ (iff_of_eq (congrArg (· ∈ _) (restrictStalkHom_germ D N y hy r')))
      exact (AddSubgroup.mem_map_iff_mem (bijective_restrictStalkHom D N y).1).symm
    · exact iff_of_eq (congrArg (fun z => moduleGerm T'.carrier ((openImage D).obj W) y.1
        ⟨y, hy, rfl⟩ (T'.rightMul r' z) = 0) (T'.res_comp _ _ e'))
  · let s' : S.obj.obj (op ((openImage D).obj W)) := s
    obtain ⟨W', h', hyW', c, hcomm, h₁, h₂⟩ :=
      hleft ((openImage_le_iff D).2 hW) s' y.1 ⟨y, hy, rfl⟩
    obtain ⟨-, hle'⟩ := exists_trace_eq D h'
    have hj : (openImage D).obj (traceOpen D W') ≤ W' := openImage_obj_map_le D W'
    refine ⟨traceOpen D W', hle', hyW', resRing R hj c, ?_, ?_⟩
    · refine hlv (hle'.trans hW) _ _ (fun l => ?_) ?_
      · rw [congrFun (resElts_restrictElts D a (hle'.trans hW)) l]
        exact Eq.mp (congrArg (Commute _)
            (resRing_resRing R (h'.trans ((openImage_le_iff D).2 hW)) hj (a l)))
          ((hcomm l).map (resRing R hj))
      · have := congrArg (T.res (homOfLE hj)) h₁
        rw [res_rightMul, bimoduleRes_smul, ← res_comp] at this
        have hs : resRing S hj (resRing S h' s') =
            resRing S ((openImage D).map (homOfLE hle')).le s' := resRing_resRing S h' hj s'
        refine Eq.trans ?_ (this.trans ?_)
        · refine Eq.trans ?_ (congrArg (fun q => T.rightMul q _) hs.symm)
          exact congrArg (T.rightMul _)
            (bimoduleRes_res hle ((openImage D).map (homOfLE (hle'.trans hW))).le e)
        · exact congrArg (resRing R hj c • ·)
            (bimoduleRes_res hle ((openImage D).map (homOfLE (hle'.trans hW))).le e).symm
    · have := congrArg (T'.res (homOfLE hj)) h₂
      rw [res_rightMul, T'.res_smul, ← res_comp] at this
      have hs : resRing S hj (resRing S h' s') =
          resRing S ((openImage D).map (homOfLE hle')).le s' := resRing_resRing S h' hj s'
      refine Eq.trans ?_ (this.trans ?_)
      · refine Eq.trans ?_ (congrArg (fun q => q • _) hs.symm)
        exact congrArg (_ • ·)
          (bimoduleRes_res hle ((openImage D).map (homOfLE (hle'.trans hW))).le e')
      · exact congrArg (T'.rightMul _)
          (bimoduleRes_res hle ((openImage D).map (homOfLE (hle'.trans hW))).le e').symm

variable {Y : TopCat.{u}} {f : X ⟶ Y} {RY : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {T : RelativeBimodule (𝟙 X) (inverseImageRing f RY.obj).obj S.obj} {V : Opens Y}
  {d : ℕ} (hUV : U ≤ (Opens.map f).obj V) {b : Fin d → RY.obj.obj (op V)}
  {e : T.carrier.obj (op U)} {T' : RelativeBimodule (𝟙 X) S.obj (inverseImageRing f RY.obj).obj}
  (hT' : TopCat.Presheaf.IsSheaf T'.carrier.presheaf) (e' : T'.carrier.obj (op U))

include hT' in
/-- **The top cohomology bimodule near a point.** -/
theorem nonempty_isoOn_topBimodule (hT : IsPresentedBy T e (pullSections hUV b))
    (hc : ∀ l l', Commute (b l) (b l')) (hreg : IsLocallyRightRegular RY b)
    (hgen : T'.IsRightGeneratedBy e')
    (hann : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (r : (inverseImageRing f RY.obj).obj.obj (op W)) (y : X)
      (hy : y ∈ W), moduleGerm T'.carrier W y hy (T'.rightMul r (T'.res (homOfLE hW) e')) = 0 ↔
        stalkGerm (SheafOfModules.unit (inverseImageRing f RY.obj)) W y hy r ∈
          ⨆ l : {l : Fin d // l.1 < d}, (stalkSMul (inverseImageRing f RY.obj) (pullSections hUV b)
            (hW hy) (SheafOfModules.unit (inverseImageRing f RY.obj)) l).range)
    (hleft : ∀ ⦃W : Opens X⦄ (hW : W ≤ U) (s : S.obj.obj (op W)), ∀ y ∈ W,
      ∃ (W' : Opens X) (h : W' ≤ W), y ∈ W' ∧
        ∃ c : (inverseImageRing f RY.obj).obj.obj (op W'),
          (∀ l, Commute c
            (resElts (inverseImageRing f RY.obj) (pullSections hUV b) (h.trans hW) l)) ∧
          T.rightMul (resRing S h s) (T.res (homOfLE (h.trans hW)) e) =
              c • T.res (homOfLE (h.trans hW)) e ∧
            resRing S h s • T'.res (homOfLE (h.trans hW)) e' =
              T'.rightMul c (T'.res (homOfLE (h.trans hW)) e'))
    {I : SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f RY.obj)) ⥤
      CochainComplex (SheafOfModules.{u} (restrictSheafRing D (inverseImageRing f RY.obj))) ℤ}
    (η : HomologicalComplex.single _ (up ℤ) 0 ⟶ I) [∀ M, QuasiIso (η.app M)]
    (hI : ∀ M q, Injective ((I.obj M).X q))
    (h : ∀ y, ∃ (U : Opens ((Opens.toTopCat X).obj D)) (_ : y ∈ U)
      (e : (partBimodule T D).carrier.obj (op U))
      (a : Fin d → (restrictSheafRing D (inverseImageRing f RY.obj)).obj.obj (op U)),
      IsPresentedBy (partBimodule T D) e a ∧ (∀ i i', Commute (a i) (a i')) ∧
        IsLocallyRightRegular (restrictSheafRing D (inverseImageRing f RY.obj)) a) :
    Nonempty (IsoOn (topBimodule η hI h) (T'.restrictSheafOpen (id_comp_inclusion' D))
      (traceOpen D U)) := by
  exact nonempty_isoOn_restrictOpen D hT' hgen hann hleft rfl HEq.rfl
    ((topFunctor (partBimodule T D) I d).obj (SheafOfModules.unit _)).isSheaf
    (exists_topSection (T := partBimodule T D) (U := traceOpen D U) η hI (hT.restrictOpen D)
      (commute_restrictElts D _ fun l l' => (hc l l').map (toGerms hUV))
      (isLocallyRightRegular_restrictElts D _ (isLocallyRightRegular_pullSections hUV b hreg)) h)

end SatakePackage.ClassicalLanglands.SixOperations.SheafRightQuotient

end
