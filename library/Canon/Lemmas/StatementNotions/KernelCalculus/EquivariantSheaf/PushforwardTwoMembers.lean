/-
Closed subschemes covered by two of the charts.
-/
import Canon.Lemmas.Algebra.Homology.TwoSupportCech
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CechSubfamily
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.StructureSheafSections
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.PushforwardSheaf

/-!
# Closed subschemes covered by two of the charts

Over an open `V` of `Y` let the closed subscheme of `J` in `X × V` be covered by two of the charts
of `X`, cut out on every intersection of charts by functions.  If every function on both charts is
a difference of functions on the charts, the Čech complex has no cohomology in positive degrees,
and if functions agreeing on both come from `V`, so do families of functions agreeing on all
intersections.

## Main results

* `GradedRingDiagram.mem_of_res_mem_of_cover`: a function is in the ideal if it is on both charts.
* `GradedRingDiagram.nonempty_homology_cech_iso_of_two`: the Čech complex is that of two charts.
* `GradedRingDiagram.isZero_homology_cech_of_bijective`, `isZero_homology_cech_of_surjective`.
* `GradedRingDiagram.isZero_homology_cech_of_two`: the vanishing for the structure sheaf.
* `GradedRingDiagram.exists_sndRing_of_two`: the functions agreeing on intersections.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace KernelCalculus.AlgebraicGeometry.GradedRingDiagram

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.GradedRingDiagram

/-- An ideal system descends along opens that contain each other. -/
theorem mem_of_res_mem {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {J : ∀ U, Ideal (X.ring U)} (hJ : ∀ {U V : P} (h : U ≤ V), ∀ x ∈ J U, X.res h x ∈ J V)
    {U V : P} (h : U ≤ V) (h' : V ≤ U) {x : X.ring U} (hx : X.res h x ∈ J V) : x ∈ J U := by
  have := hJ h' _ hx
  rwa [X.res_trans, X.res_self] at this

/-- A multiple by a power of each of functions generating the unit ideal modulo `J`. -/
theorem mem_of_pow_mul_mem {R : Type} [CommRing R] {κ : Type} (g : κ → R) (J : Ideal R)
    (hspan : Ideal.span (Set.range g) ⊔ J = ⊤) {e : R} (he : ∀ k, ∃ m : ℕ, g k ^ m * e ∈ J) :
    e ∈ J := by
  let K : Ideal R := Submodule.comap (LinearMap.toSpanSingleton R R e) J
  have hK : K.radical = ⊤ := by
    rw [← top_le_iff, ← hspan, sup_le_iff, Ideal.span_le]
    refine ⟨?_, fun x hx => Ideal.le_radical (show x • e ∈ J from J.mul_mem_right _ hx)⟩
    rintro _ ⟨k, rfl⟩
    obtain ⟨m, hm⟩ := he k
    exact ⟨m, hm⟩
  have h1 : (1 : R) ∈ K := (Ideal.eq_top_iff_one K).1 (Ideal.radical_eq_top.1 hK)
  simpa [K] using h1

variable {ι : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] {Q : Type} [Preorder Q]
  {X : GradedRingDiagram {s : Finset ι // s.Nonempty}} {Y : GradedRingDiagram Q}
  {J : ∀ U, Ideal ((X.prod Y).ring U)}
  (hJ : ∀ {U V : {s : Finset ι // s.Nonempty} × Q} (h : U ≤ V), ∀ x ∈ J U,
    (X.prod Y).res h x ∈ J V)
  (hJ₀ : ∀ U, ∀ x ∈ J U, ∀ d, ((X.prod Y).coaction U x).coeff d ∈ J U)
  (hcoh : IsCoherent (structureSheaf J hJ)) (f : Fin 2 → ι) (V : Q)

/-- The open of some of the two charts. -/
@[reducible] def twoOpen (t : Finset (Fin 2)) : {s : Finset ι // s.Nonempty} × Q :=
  (chartPos (t.image f), V)

theorem twoOpen_le {t t' : Finset (Fin 2)} (ht : t.Nonempty) (h : t ⊆ t') :
    twoOpen f V t ≤ twoOpen f V t' :=
  ⟨chartPos_mono (ht.image f) (Finset.image_subset_image h), le_rfl⟩

theorem le_twoOpen_left : twoOpen f V {0} ≤ twoOpen f V {0, 1} :=
  twoOpen_le f V (Finset.singleton_nonempty _) (by simp)

theorem le_twoOpen_right : twoOpen f V {1} ≤ twoOpen f V {0, 1} :=
  twoOpen_le f V (Finset.singleton_nonempty _) (by simp)

/-- The hypothesis that the two charts cover the subscheme on every intersection of charts. -/
def IsTwoCover (J : ∀ U, Ideal ((X.prod Y).ring U)) : Prop :=
  ∀ (s : Finset ι) (hs : s.Nonempty),
    ∃ g : Fin 2 → X.ring (chartPos (s ∪ (∅ : Finset (Fin 2)).image f)),
      (∀ t : Finset (Fin 2),
        letI := (X.res (monotone_subfamily (fun hS h => chartPos_mono hS h) f hs
          t.empty_subset)).toRingHom.toAlgebra
        IsLocalization.Away (∏ k ∈ t, g k) (X.ring (chartPos (s ∪ t.image f)))) ∧
      Ideal.span (Set.range fun k => fstRing X Y V _ (g k)) ⊔
        J (chartPos (s ∪ (∅ : Finset (Fin 2)).image f), V) = ⊤

variable (hcov : IsTwoCover f V J)

include hJ hJ₀ hcoh hcov in
/-- A function on an intersection of charts is in the ideal if it is so on the two covering
charts. -/
theorem mem_of_res_mem_of_cover (s : Finset ι) (hs : s.Nonempty)
    (e : (X.prod Y).ring (chartPos s, V))
    (he : ∀ k, (X.prod Y).res (show (chartPos s, V) ≤ (chartPos (s ∪ {f k}), V) from
      ⟨chartPos_mono hs Finset.subset_union_left, le_rfl⟩) e ∈
        J (chartPos (s ∪ {f k}), V)) : e ∈ J (chartPos s, V) := by
  obtain ⟨g, hg, hspan⟩ := hcov s hs
  let U₀ : {s : Finset ι // s.Nonempty} := chartPos (s ∪ (∅ : Finset (Fin 2)).image f)
  have h₀ : (chartPos s, V) ≤ (U₀, V) := ⟨chartPos_mono hs Finset.subset_union_left, le_rfl⟩
  have h₀' : (U₀, V) ≤ (chartPos s, V) :=
    ⟨chartPos_mono (hs.mono Finset.subset_union_left) (by simp), le_rfl⟩
  refine mem_of_res_mem hJ h₀ h₀' (mem_of_pow_mul_mem _ _ hspan fun k => ?_)
  have hle : (U₀, V) ≤ (chartPos (s ∪ ({k} : Finset (Fin 2)).image f), V) :=
    ⟨monotone_subfamily (fun hS h => chartPos_mono hS h) f hs (Finset.empty_subset _), le_rfl⟩
  have hg' := hg {k}
  rw [Finset.prod_singleton] at hg'
  have := hcoh.isLocalizedModule_totRes hle _ (isLocalization_away_fstRing hle (g k) hg')
  let E := totStructureEquiv J hJ (U₀, V) hJ₀
  let z : Tot (structureSheaf J hJ) (U₀, V) :=
    E.symm (Ideal.Quotient.mk _ ((X.prod Y).res h₀ e))
  have hz : totRes (structureSheaf J hJ) hle z = 0 := by
    refine (totStructureEquiv J hJ _ hJ₀).injective ?_
    rw [totStructureEquiv_totRes, map_zero, Ideal.Quotient.eq_zero_iff_mem,
      (X.prod Y).res_trans]
    have hk : (chartPos (s ∪ {f k}), V) ≤ (chartPos (s ∪ ({k} : Finset (Fin 2)).image f), V) :=
      ⟨chartPos_mono (hs.mono Finset.subset_union_left) (by simp), le_rfl⟩
    have := hJ hk _ (he k)
    rwa [(X.prod Y).res_trans] at this
  have h0 : (totResHom (structureSheaf J hJ) hle).hom z =
      (totResHom (structureSheaf J hJ) hle).hom 0 := by
    rw [map_zero]
    exact hz
  obtain ⟨⟨_, r, rfl⟩, hr⟩ := IsLocalizedModule.exists_of_eq
    (S := Submonoid.powers (fstRing X Y V U₀ (g k)))
    (f := (totResHom (structureSheaf J hJ) hle).hom)
    h0
  refine ⟨r, Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  have h1 : E ((fstRing X Y V U₀ (g k)) ^ r • z) = 0 := by
    rw [show (fstRing X Y V U₀ (g k)) ^ r • z = 0 from hr.trans (smul_zero _), map_zero]
  rw [map_smul, LinearEquiv.apply_symm_apply] at h1
  exact h1

include hJ hJ₀ hcoh hcov in
/-- **Families of functions agreeing on intersections come from `V`** if the pairs on the two
charts do. -/
theorem exists_sndRing_of_two
    (hagree : ∀ (p : (X.prod Y).ring (twoOpen f V {0})) (q : (X.prod Y).ring (twoOpen f V {1})),
      (X.prod Y).res (le_twoOpen_left f V) p - (X.prod Y).res (le_twoOpen_right f V) q ∈
          J (twoOpen f V {0, 1}) →
        ∃ b, p - sndRing X Y V _ b ∈ J (twoOpen f V {0}) ∧
          q - sndRing X Y V _ b ∈ J (twoOpen f V {1}))
    (a : ∀ j : ι, (X.prod Y).ring (chartPos {j}, V))
    (ha : ∀ j j' : ι,
      (X.prod Y).res (pair_le chartPos (fun hS h => chartPos_mono hS h) V
          (Finset.singleton_nonempty j) (show {j} ⊆ ({j, j'} : Finset ι) by simp)) (a j) -
        (X.prod Y).res (pair_le chartPos (fun hS h => chartPos_mono hS h) V
          (Finset.singleton_nonempty j') (show {j'} ⊆ ({j, j'} : Finset ι) by simp)) (a j') ∈
        J (chartPos {j, j'}, V)) :
    ∃ b, ∀ j, a j - sndRing X Y V (chartPos {j}) b ∈ J (chartPos {j}, V) := by
  have hr {U U' : {s : Finset ι // s.Nonempty}} (h : (U, V) ≤ (U', V)) (b : Y.ring V) :
      (X.prod Y).res h (sndRing X Y V U b) = sndRing X Y V U' b := res_sndRing_fst V h b
  have hle (k : Fin 2) : (chartPos {f k}, V) ≤ twoOpen f V {k} :=
    ⟨chartPos_mono (Finset.singleton_nonempty _) (by simp), le_rfl⟩
  have hge (k : Fin 2) : twoOpen f V {k} ≤ (chartPos {f k}, V) :=
    ⟨chartPos_mono ((Finset.singleton_nonempty k).image f) (by simp), le_rfl⟩
  have h01 : (chartPos {f 0, f 1}, V) ≤ twoOpen f V {0, 1} :=
    ⟨chartPos_mono (Finset.insert_nonempty _ _) (by simp), le_rfl⟩
  obtain ⟨b, hb₀, hb₁⟩ := hagree ((X.prod Y).res (hle 0) (a (f 0)))
    ((X.prod Y).res (hle 1) (a (f 1))) (by
      have := hJ h01 _ (ha (f 0) (f 1))
      rw [map_sub, (X.prod Y).res_trans, (X.prod Y).res_trans] at this
      rwa [(X.prod Y).res_trans, (X.prod Y).res_trans])
  have hb : ∀ k : Fin 2, a (f k) - sndRing X Y V _ b ∈ J (chartPos {f k}, V) := by
    intro k
    refine mem_of_res_mem hJ (hle k) (hge k) ?_
    rw [map_sub, hr]
    fin_cases k
    · exact hb₀
    · exact hb₁
  refine ⟨b, fun j => mem_of_res_mem_of_cover hJ hJ₀ hcoh f V hcov {j}
    (Finset.singleton_nonempty j) _ fun k => ?_⟩
  have hpair : (chartPos {j, f k}, V) ≤ (chartPos ({j} ∪ {f k}), V) :=
    ⟨chartPos_mono (Finset.insert_nonempty _ _) (by simp), le_rfl⟩
  have hk : (chartPos {f k}, V) ≤ (chartPos {j, f k}, V) :=
    ⟨chartPos_mono (Finset.singleton_nonempty _) (by simp), le_rfl⟩
  have := add_mem (hJ hpair _ (ha j (f k))) (hJ (hk.trans hpair) _ (hb k))
  rw [map_sub, map_sub, (X.prod Y).res_trans, (X.prod Y).res_trans, hr, sub_add_sub_cancel] at this
  rw [map_sub, hr]
  exact this

section Vanishing

/-- The Čech system over the subsets of the two indices. -/
@[reducible] def twoSystem : (X.prod Y).Modules ⥤ Finset (Fin 2) ⥤ ModuleCat.{0} (Y.ring V) :=
  cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (show Monotone (fun t : Finset (Fin 2) => t.image f) from
        fun _ _ h => Finset.image_subset_image h).functor

instance : (twoSystem (X := X) (Y := Y) f V).Additive where

include hJ hJ₀ in
/-- Every section on both charts is a difference of sections on the charts. -/
theorem surjective_pairDifference
    (hsurj : ∀ y : (X.prod Y).ring (twoOpen f V {0, 1}), ∃ p q,
      y - ((X.prod Y).res (le_twoOpen_right f V) q - (X.prod Y).res (le_twoOpen_left f V) p) ∈
        J (twoOpen f V {0, 1})) :
    Function.Surjective (FinsetComplex.pairDifference
      ((twoSystem (X := X) (Y := Y) f V).obj (structureSheaf J hJ)) 0 1) := by
  let M := structureSheaf J hJ
  let G := (twoSystem (X := X) (Y := Y) f V).obj M
  intro y
  have hne (t : Finset (Fin 2)) (ht : t.Nonempty) : (t.image f).Nonempty := ht.image f
  let E (t : Finset (Fin 2)) := totStructureEquiv J hJ (twoOpen f V t) hJ₀
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective
    (E {0, 1} (valueAt (pos := chartPos) y (hne _ (Finset.insert_nonempty _ _))))
  obtain ⟨a, b, hab⟩ := hsurj r
  let x₀ : G.obj {0} := fun _ => (E {0}).symm (Ideal.Quotient.mk _ a)
  let x₁ : G.obj {1} := fun _ => (E {1}).symm (Ideal.Quotient.mk _ b)
  refine ⟨(x₀, x₁), valueAt_ext fun hS => (E {0, 1}).injective ?_⟩
  rw [FinsetComplex.pairDifference_apply]
  have h₀ : valueAt (FinsetComplex.trans G (show {0} ⊆ ({0, 1} : Finset (Fin 2)) by simp) x₀) hS =
      totRes (structureSheaf J hJ) (le_twoOpen_left f V) ((E {0}).symm (Ideal.Quotient.mk _ a)) :=
    cechTrans_apply chartPos (fun hS h => chartPos_mono hS h) V M
      (Finset.image_subset_image (by simp)) (hne _ (Finset.singleton_nonempty _)) hS x₀
  have h₁ : valueAt (FinsetComplex.trans G (show {1} ⊆ ({0, 1} : Finset (Fin 2)) by simp) x₁) hS =
      totRes (structureSheaf J hJ) (le_twoOpen_right f V) ((E {1}).symm (Ideal.Quotient.mk _ b)) :=
    cechTrans_apply chartPos (fun hS h => chartPos_mono hS h) V M
      (Finset.image_subset_image (by simp)) (hne _ (Finset.singleton_nonempty _)) hS x₁
  refine (congrArg (E {0, 1}) (congrArg₂ (· - ·) h₁ h₀)).trans ?_
  refine ((E {0, 1}).map_sub _ _).trans ?_
  refine (congrArg₂ (· - ·) (totStructureEquiv_totRes J hJ hJ₀ (le_twoOpen_right f V) b)
    (totStructureEquiv_totRes J hJ hJ₀ (le_twoOpen_left f V) a)).trans ?_
  rw [← map_sub]
  exact (Ideal.Quotient.eq.2 hab).symm.trans hr

omit [LinearOrder ι] in
/-- The subsets of two indices form a system supported on the two. -/
theorem isSupportedOnPair_twoSystem (G : Finset (Fin 2) ⥤ ModuleCat.{0} (Y.ring V)) :
    FinsetComplex.IsSupportedOnPair G 0 1 :=
  ⟨Fin.zero_lt_one, fun _ hS => absurd (fun k _ => by fin_cases k <;> simp) hS⟩

include hcov in
/-- **The Čech complex of a coherent sheaf killed by the ideal** is that of the two charts. -/
theorem nonempty_homology_cech_iso_of_two (M : (X.prod Y).Modules) (hM : IsCoherent M)
    (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot M U, b • x = 0) (q : ℕ) :
    Nonempty (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ) ≅
      (FinsetComplex.complex ((twoSystem (X := X) (Y := Y) f V).obj M)).homology q) := by
  let K := (HomologicalComplex.single (X.prod Y).Modules (ComplexShape.up ℤ) 0).obj M
  let Φ := cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V
  have hK (p : ℤ) : IsCoherent (K.X p) := by
    rcases eq_or_ne p 0 with rfl | hp
    · exact hM.of_iso (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).symm
    · exact IsCoherent.of_isZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ hp)
  have hkill' (U : {s : Finset ι // s.Nonempty} × Q) (p : ℤ) (b : (X.prod Y).ring U) (hb : b ∈ J U)
      (x : Tot (K.X p) U) : b • x = 0 := by
    rcases eq_or_ne p 0 with rfl | hp
    · let e := (totFunctor (X := X.prod Y) U).mapIso
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M)
      refine e.toLinearEquiv.injective ?_
      exact ((e.toLinearEquiv.map_smul b x).trans (hkill U b hb _)).trans
        (map_zero e.toLinearEquiv).symm
    · have : Subsingleton (Tot (K.X p) U) :=
        ModuleCat.subsingleton_of_isZero ((totFunctor (X := X.prod Y) U).map_isZero
        (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M p hp))
      exact Subsingleton.elim (b • x) 0
  have haug : ∀ s : Finset ι, s.Nonempty → QuasiIso (AlternatingCech.augmentation
      ((AlternatingCech.unionSystem f ((AlternatingCech.system Φ).obj K)).obj s)) := by
    intro s hs
    obtain ⟨g, hg, hspan⟩ := hcov s hs
    exact quasiIso_augmentation_unionSystem_cechSystem (fun hS h => chartPos_mono hS h) f hs V K
      hK g hg _ (fun p b hb x => hkill' _ p b hb x) hspan
  obtain ⟨e, -⟩ := AlternatingCech.exists_homology_pullback_iso f
    ((AlternatingCech.system Φ).obj K) haug (q : ℤ)
  obtain ⟨i⟩ := AlternatingCech.homology_totalOn_single_iso
    (twoSystem (X := X) (Y := Y) f V) (Iso.refl M) (Int.natCast_nonneg q)
  rw [show ((q : ℤ) - 0).toNat = q by simp] at i
  exact ⟨e ≪≫ (HomologicalComplex.homologyFunctor _ _ (q : ℤ)).mapIso
    ((AlternatingCech.cech (Fin 2) _).mapIso (NatIso.ofComponents
      (F := AlternatingCech.pullbackSystem f ((AlternatingCech.system Φ).obj K))
      (G := (AlternatingCech.system (twoSystem (X := X) (Y := Y) f V)).obj K)
      (fun t => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
        fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)
      fun {_ _} _ => HomologicalComplex.hom_ext _ _ fun _ =>
        (Category.comp_id _).trans (Category.id_comp _).symm)) ≪≫ i⟩

include hcov in
/-- **The Čech complex has no cohomology in positive degrees** if every section on both charts is
a difference of sections on the charts. -/
theorem isZero_homology_cech_of_surjective (M : (X.prod Y).Modules) (hM : IsCoherent M)
    (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot M U, b • x = 0)
    (hsurj : Function.Surjective
      (FinsetComplex.pairDifference ((twoSystem (X := X) (Y := Y) f V).obj M) 0 1))
    {q : ℕ} (hq : 1 ≤ q) : IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ)) := by
  obtain ⟨e⟩ := nonempty_homology_cech_iso_of_two f V hcov M hM hkill q
  refine IsZero.of_iso ?_ e
  let G := (twoSystem (X := X) (Y := Y) f V).obj M
  have hsupp := isSupportedOnPair_twoSystem V G
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · obtain rfl : q = 1 := by omega
    obtain ⟨j⟩ := hsupp.nonempty_homology_one_iso
    refine IsZero.of_iso ?_ j
    have : Subsingleton
        (G.obj {0, 1} ⧸ LinearMap.range (FinsetComplex.pairDifference G 0 1)) :=
      Submodule.Quotient.subsingleton_iff.2 (LinearMap.range_eq_top.2 hsurj)
    exact ModuleCat.isZero_of_subsingleton _
  · exact hsupp.isZero_homology_of_two_le hq2

include hcov in
/-- **The Čech complex has no cohomology** if the sections on both charts are the differences of
sections on the charts, each in one way. -/
theorem isZero_homology_cech_of_bijective (M : (X.prod Y).Modules) (hM : IsCoherent M)
    (hkill : ∀ U, ∀ b ∈ J U, ∀ x : Tot M U, b • x = 0)
    (hbij : Function.Bijective
      (FinsetComplex.pairDifference ((twoSystem (X := X) (Y := Y) f V).obj M) 0 1))
    (q : ℕ) : IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ)) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨e⟩ := nonempty_homology_cech_iso_of_two f V hcov M hM hkill 0
    obtain ⟨j⟩ := (isSupportedOnPair_twoSystem V
      ((twoSystem (X := X) (Y := Y) f V).obj M)).nonempty_homology_zero_iso
    refine IsZero.of_iso ?_ (e ≪≫ j)
    rw [LinearMap.ker_eq_bot.2 hbij.1]
    exact ModuleCat.isZero_of_subsingleton _
  · exact isZero_homology_cech_of_surjective f V hcov M hM hkill hbij.2 hq

include hJ hJ₀ hcoh hcov in
/-- **The Čech complex of the structure sheaf has no cohomology in positive degrees** if every
function on both charts is a difference of functions on the charts. -/
theorem isZero_homology_cech_of_two
    (hsurj : ∀ y : (X.prod Y).ring (twoOpen f V {0, 1}), ∃ p q,
      y - ((X.prod Y).res (le_twoOpen_right f V) q - (X.prod Y).res (le_twoOpen_left f V) p) ∈
        J (twoOpen f V {0, 1}))
    {q : ℕ} (hq : 1 ≤ q) : IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
            (structureSheaf J hJ))).homology (q : ℤ)) := by
  refine isZero_homology_cech_of_surjective f V hcov _ hcoh (fun U b hb x => ?_)
    (surjective_pairDifference hJ hJ₀ f V hsurj) hq
  refine (totStructureEquiv J hJ U hJ₀).injective ?_
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (totStructureEquiv J hJ U hJ₀ x)
  refine ((totStructureEquiv J hJ U hJ₀).map_smul b x).trans (Eq.trans ?_ (map_zero _).symm)
  refine (congrArg (b • ·) hc.symm).trans ?_
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right c _ hb)

end Vanishing

/-- **A sheaf whose Čech complexes are exact has no derived pushforward.** -/
theorem isZero_pushforwardSnd_single (M : (X.prod Y).Modules)
    (h : ∀ (V : Q) (q : ℕ), IsZero (((AlternatingCech.totalOn
        (cechSystem (X := X) (Y := Y) chartPos (fun hS h => chartPos_mono hS h) V)
        (AlternatingCech.isUpperFamily_nonemptyFamily ι)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)).homology (q : ℤ))) :
    IsZero ((derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
  let D := (derivedPushforwardSnd X Y).obj ((DerivedCategory.singleFunctor _ 0).obj M)
  have hz (n : ℤ) : IsZero ((DerivedCategory.homologyFunctor Y.Modules n).obj D) := by
    rcases lt_or_ge n 0 with hn | hn
    · exact isZero_homology_pushforwardSnd_of_neg M hn
    · obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      obtain ⟨i⟩ := nonempty_homology_pushforwardSnd_iso M q (S := pushforwardSystem M) rfl
      exact (isZero_homology_complex_of_cech M fun V => h V q).of_iso i
  have : D.IsLE (-1) := (DerivedCategory.isLE_iff D (-1)).2 fun n _ => hz n
  have : D.IsGE 0 := (DerivedCategory.isGE_iff D 0).2 fun n _ => hz n
  exact DerivedCategory.TStructure.t.isZero D (-1) 0 (by norm_num)

end KernelCalculus.AlgebraicGeometry.GradedRingDiagram

end
