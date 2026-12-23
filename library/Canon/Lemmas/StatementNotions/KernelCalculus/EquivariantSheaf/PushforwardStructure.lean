/-
Closed subschemes whose pushforward is the structure sheaf of a closed subscheme.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.StructureSheaf
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardSheaf

/-!
# Closed subschemes whose pushforward is the structure sheaf of a closed subscheme

Let ideals `J` on `X × Y` and `I` on `Y` be given, the functions of `I` vanishing on the subscheme
of `J`.  If the functions on the subscheme in the charts of `X` that agree on intersections are
those of exactly one function on the subscheme of `I`, and the Čech complexes have no cohomology in
positive degrees, then the derived pushforward of the structure sheaf of `J` is that of `I`.

## Main results

* `GradedRingDiagram.coeff_coaction_sndRing`: the functions of the second factor keep weights.
* `GradedRingDiagram.structureToChart`: the pullback of functions.
* `GradedRingDiagram.nonempty_pushforwardSnd_structureSheaf_iso`: the criterion.
-/

open CategoryTheory Limits TensorProduct LaurentCoaction

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

open Subquotient

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The parts of pure weight of a function of the second factor. -/
theorem coeff_coaction_sndRing (U : P) (V : Q) (b : Y.ring V) (d : ℤ) :
    ((X.prod Y).coaction (U, V) (sndRing X Y V U b)).coeff d =
      sndRing X Y V U ((Y.coaction V b).coeff d) := by
  induction b using piece_induction with
  | hadd a b ha hb => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ha, hb]
  | hpiece i b hb =>
    have hb' : sndRing X Y V U b ∈ (X.prod Y).piece (U, V) i := one_tmul_mem_piece hb
    rw [(mem_piece _).1 hb', (mem_piece _).1 hb, coeff_C_mul_T, coeff_C_mul_T]
    split_ifs
    · rfl
    · exact (map_zero _).symm

/-- Restriction along the first factor fixes the functions of the second. -/
theorem res_sndRing_pair {U U' : P} {V V' : Q} (h : U ≤ U') (h' : V ≤ V') (b : Y.ring V) :
    (X.prod Y).res (show ((U, V) : P × Q) ≤ (U', V') from ⟨h, h'⟩) (sndRing X Y V U b) =
      sndRing X Y V' U' (Y.res h' b) := by
  refine (Algebra.TensorProduct.map_tmul _ _ (1 : X.ring U) b).trans ?_
  rw [map_one]
  rfl

section Pullback

variable {ι : Type} (pos : Finset ι → P) {J : ∀ U, Ideal ((X.prod Y).ring U)}
  (hJ : ∀ {U V : P × Q} (h : U ≤ V), ∀ x ∈ J U, (X.prod Y).res h x ∈ J V)
  {I : ∀ V, Ideal (Y.ring V)} (hI : ∀ {U V : Q} (h : U ≤ V), ∀ x ∈ I U, Y.res h x ∈ I V)
  (hmap : ∀ (U : P) (V : Q), ∀ b ∈ I V, sndRing X Y V U b ∈ J (U, V))

include hmap in
/-- The pullback of sections over one open of the first factor. -/
def structurePullback (U : P) (A : Y.Site) :
    (structureSheaf I hI).obj.obj A →ₗ[ℂ] (structureSheaf J hJ).obj.obj (siteAt X Y U A) :=
  Submodule.mapQ _ _
    (LinearMap.restrict
      (show (PUnit → Y.ring A.pos) →ₗ[ℂ] (PUnit → (X.prod Y).ring (U, A.pos)) from
        LinearMap.pi fun _ =>
          (Algebra.TensorProduct.includeRight :
            Y.ring A.pos →ₐ[ℂ] X.ring U ⊗[ℂ] Y.ring A.pos).toLinearMap ∘ₗ
              LinearMap.proj PUnit.unit)
      fun _ hv => ⟨Submodule.mem_top, fun _ => one_tmul_mem_piece (hv.2 PUnit.unit)⟩)
    fun v hv => (mem_den_iff (hI := hJ) _).2 (hmap U A.pos _ ((mem_den_iff (hI := hI) v.1).1 hv))

theorem structurePullback_sectionOf (U : P) (A : Y.Site) (f : Y.ring A.pos)
    (hf : f ∈ Y.piece A.pos A.wt) :
    structurePullback hJ hI hmap U A (sectionOf A f hf) =
      sectionOf (siteAt X Y U A) (sndRing X Y A.pos U f) (one_tmul_mem_piece hf) :=
  rfl

/-- The pullback of sections commutes with restrictions. -/
theorem structurePullback_map {U U' : P} (h : U ≤ U') {A B : Y.Site} (t : A ⟶ B)
    (x : (structureSheaf I hI).obj.obj A) :
    (structureSheaf J hJ).obj.map (siteHom h t) (structurePullback hJ hI hmap U A x) =
      structurePullback hJ hI hmap U' B ((structureSheaf I hI).obj.map t x) := by
  obtain ⟨f, hf, rfl⟩ := exists_eq_sectionOf x
  by_cases hAB : A.pos ≤ B.pos
  · have hm : t.1 * Y.res hAB f ∈ Y.piece B.pos B.wt := by
      rw [show B.wt = (B.wt - A.wt) + A.wt by ring]
      exact mul_mem_piece t.2.1 (res_mem_piece hAB hf)
    have e : (siteHom (X := X) h t).1 * (X.prod Y).res
        (show ((U, A.pos) : P × Q) ≤ (U', B.pos) from ⟨h, hAB⟩) (sndRing X Y A.pos U f) =
          sndRing X Y B.pos U' (t.1 * Y.res hAB f) := by
      rw [res_sndRing_pair h hAB, map_mul]
      rfl
    rw [map_sectionOf t hAB (hg := hm), structurePullback_sectionOf, structurePullback_sectionOf]
    refine (map_sectionOf (siteHom h t) (show ((U, A.pos) : P × Q) ≤ (U', B.pos) from ⟨h, hAB⟩)
      (hg := e ▸ one_tmul_mem_piece hm)).trans (sectionOf_eq_iff.2 ?_)
    rw [e, sub_self]
    exact zero_mem _
  · obtain rfl : t = 0 := Subtype.ext (t.2.2 hAB)
    have hzero {R : Type} [Preorder R] {Z : GradedRingDiagram R} (M : Z.Modules) (A B : Z.Site) :
        M.obj.map (0 : A ⟶ B) = 0 := by
      have := M.property (1 : ℂ) (0 : A ⟶ B) 0
      simpa only [smul_zero, one_smul, add_zero, left_eq_add] using this
    rw [show siteHom (X := X) h (0 : A ⟶ B) = 0 from Subtype.ext (tmul_zero _ _), hzero, hzero]
    exact (map_zero (structurePullback hJ hI hmap U' B)).symm

/-- The pullback of functions as a map to the restriction of the sheaf. -/
def structureToChart (S : Finset ι) : structureSheaf I hI ⟶ sndObj pos (structureSheaf J hJ) S :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom
        (LinearMap.pi fun _ => structurePullback hJ hI hmap (pos S) A)
      naturality := fun _ _ t => ModuleCat.hom_ext <| LinearMap.ext fun x => funext fun _ =>
        (structurePullback_map hJ hI hmap (le_refl (pos S)) t x).symm }

end Pullback

section Charts

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}}
  {J : ∀ U, Ideal ((X.prod Y).ring U)}
  (hJ : ∀ {U V : {s : Finset ι // s.Nonempty} × Q} (h : U ≤ V), ∀ x ∈ J U,
    (X.prod Y).res h x ∈ J V)
  {I : ∀ V, Ideal (Y.ring V)} (hI : ∀ {U V : Q} (h : U ≤ V), ∀ x ∈ I U, Y.res h x ∈ I V)
  (hJ₀ : ∀ U, ∀ x ∈ J U, ∀ d, ((X.prod Y).coaction U x).coeff d ∈ J U)
  (hmap : ∀ U V, ∀ b ∈ I V, sndRing X Y V U b ∈ J (U, V))

include hJ₀ hmap in
/-- **Criterion**: the derived pushforward of the structure sheaf of `J` is that of `I`. -/
theorem nonempty_pushforwardSnd_structureSheaf_iso
    (hinj : ∀ V b, (∀ j : ι, sndRing X Y V (chartPos {j}) b ∈ J (chartPos {j}, V)) → b ∈ I V)
    (hglue : ∀ (V : Q) (f : ∀ j : ι, (X.prod Y).ring (chartPos {j}, V)),
      (∀ j j' : ι,
        (X.prod Y).res (pair_le chartPos (fun hS h => chartPos_mono hS h) V
            (Finset.singleton_nonempty j) (show {j} ⊆ ({j, j'} : Finset ι) by simp)) (f j) -
          (X.prod Y).res (pair_le chartPos (fun hS h => chartPos_mono hS h) V
            (Finset.singleton_nonempty j') (show {j'} ⊆ ({j, j'} : Finset ι) by simp)) (f j') ∈
          J (chartPos {j, j'}, V)) →
        ∃ b, ∀ j, f j - sndRing X Y V (chartPos {j}) b ∈ J (chartPos {j}, V))
    (hvan : ∀ (V : Q) (q : ℕ), 1 ≤ q → IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
            (structureSheaf J hJ))).homology (q : ℤ))) :
    Nonempty ((derivedPushforwardSnd X Y).obj
        ((DerivedCategory.singleFunctor _ 0).obj (structureSheaf J hJ)) ≅
      (DerivedCategory.singleFunctor _ 0).obj (structureSheaf I hI)) := by
  let M := structureSheaf J hJ
  have htrans {j : ι} {T : Finset ι} (h : {j} ⊆ T) (A : Y.Site)
      (s : (evalAt A).obj ((pushforwardSystem M).obj {j})) :
      sndAt ((evalAt A).map (FinsetComplex.trans (pushforwardSystem M) h) s)
          ((Finset.singleton_nonempty j).mono h) =
        M.obj.map (siteHom (chartPos_mono (Finset.singleton_nonempty j) h) (𝟙 A))
          (sndAt s (Finset.singleton_nonempty j)) :=
    sndTrans_apply chartPos (fun hS h => chartPos_mono hS h) M (S := {j}) h
      (Finset.singleton_nonempty j) ((Finset.singleton_nonempty j).mono h) A s
  have hone {U U' : {s : Finset ι // s.Nonempty}} (h : U ≤ U') (A : Y.Site)
      (f : (X.prod Y).ring (U', A.pos)) :
      (show (X.prod Y).ring (U', A.pos) from (siteHom (X := X) h (𝟙 A)).1) * f = f :=
    (congrArg (fun c : (X.prod Y).ring (U', A.pos) => c * f)
      (show (show (X.prod Y).ring (U', A.pos) from (siteHom (X := X) h (𝟙 A)).1) = 1 from
        Algebra.TensorProduct.one_def.symm)).trans (one_mul f)
  refine nonempty_pushforwardSnd_single_iso (fun j => structureToChart chartPos hJ hI hmap {j})
    (fun j j' => ?_) (fun A (x : (structureSheaf I hI).obj.obj A) hx => ?_) (fun A s hs => ?_) hvan
  · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun A => ModuleCat.hom_ext
      (LinearMap.ext fun x => sndAt_ext fun hS => ?_)))
    refine (htrans (show {j} ⊆ ({j, j'} : Finset ι) by simp) A
      ((structureToChart chartPos hJ hI hmap {j}).hom.app A x)).trans (Eq.trans ?_
        (htrans (show {j'} ⊆ ({j, j'} : Finset ι) by simp) A
          ((structureToChart chartPos hJ hI hmap {j'}).hom.app A x)).symm)
    exact (structurePullback_map hJ hI hmap _ (𝟙 A) x).trans
      (structurePullback_map hJ hI hmap _ (𝟙 A) x).symm
  · obtain ⟨f, hf, rfl⟩ := exists_eq_sectionOf x
    refine (sectionOf_eq_iff (g := 0) (hg := zero_mem _)).2 ?_ |>.trans
      (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => rfl)))
    rw [sub_zero]
    refine hinj A.pos f fun j => ?_
    have h := congrArg (fun y => sndAt y (Finset.singleton_nonempty j)) (hx j)
    have h' : (sectionOf (siteAt X Y (chartPos {j}) A) (sndRing X Y A.pos (chartPos {j}) f)
        (one_tmul_mem_piece hf) : M.obj.obj _) =
          sectionOf (siteAt X Y (chartPos {j}) A) 0 (zero_mem _) :=
      h.trans (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => rfl)))
    simpa only [sub_zero] using sectionOf_eq_iff.1 h'
  · choose f hf hs' using fun j => exists_eq_sectionOf (sndAt (s j) (Finset.singleton_nonempty j))
    obtain ⟨b, hb⟩ := hglue A.pos f fun j j' => by
      have h := congrArg (fun y => sndAt y (Finset.insert_nonempty j {j'})) (hs j j')
      replace h := (htrans _ A (s j)).symm.trans (h.trans (htrans _ A (s j')))
      rw [hs' j, hs' j'] at h
      have hm (k : ι) (hk : {k} ⊆ ({j, j'} : Finset ι)) :
          (siteHom (X := X) (chartPos_mono (Finset.singleton_nonempty k) hk) (𝟙 A)).1 *
            (X.prod Y).res (show (chartPos {k}, A.pos) ≤ (chartPos {j, j'}, A.pos) from
              ⟨chartPos_mono (Finset.singleton_nonempty k) hk, le_rfl⟩) (f k) ∈
            (X.prod Y).piece (chartPos {j, j'}, A.pos) A.wt := by
        rw [hone]
        exact res_mem_piece _ (hf k)
      have h' := sectionOf_eq_iff.1 (((map_sectionOf _ _
        (hg := hm j (by simp))).symm.trans h).trans (map_sectionOf _ _ (hg := hm j' (by simp))))
      rw [hone, hone] at h'
      exact h'
    refine ⟨(show (structureSheaf I hI).obj.obj A from
      sectionOf A _ (coeff_mem_piece (Y.isCoaction A.pos) b A.wt)), fun j =>
      sndAt_ext fun _ => ?_⟩
    refine ((structurePullback_sectionOf hJ hI hmap (chartPos {j}) A _
      (coeff_mem_piece (Y.isCoaction A.pos) b A.wt)).trans
        ((sectionOf_eq_iff (g := f j) (hg := hf j)).2 ?_)).trans (hs' j).symm
    rw [← neg_sub]
    refine neg_mem ?_
    have h := hJ₀ _ _ (hb j) A.wt
    rw [map_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_coaction_sndRing,
      (mem_piece _).1 (hf j), coeff_C_mul_T, if_pos rfl] at h
    exact h

end Charts

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
