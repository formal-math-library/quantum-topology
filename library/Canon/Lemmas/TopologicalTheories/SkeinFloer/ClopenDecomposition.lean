/-
Hypercohomology over a finite decomposition into open pieces.
-/
import Canon.Lemmas.ClassicalLanglands.Acyclic.Hypercohomology
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque
import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors

/-!
# Hypercohomology over a finite decomposition into open pieces

If `X` is the disjoint union of finitely many open subspaces `Y i`, the hypercohomology of a
bounded below complex of sheaves on `X` is the product of those of its restrictions.

* `FarTopology.SkeinFloer.sectionsPieceIncl`: sections over a piece, extended by zero.
* `FarTopology.SkeinFloer.nonempty_hypercohomology_linearEquiv_pi`: the decomposition.
* `FarTopology.SkeinFloer.finite_finrank_hypercohomology_eq_card`: with one-dimensional pieces
  the dimension is the number of pieces.
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite TopCat.Sheaf.Microlocal
open ClassicalLanglands

noncomputable section

namespace FarTopology.SkeinFloer

variable {k : Type u} [CommRing k] {X Y : TopCat.{u}} {j : Y ⟶ X}

/-- Restriction to an open subspace preserves finite limits. -/
theorem openRestrict_preservesFiniteLimits (hj : IsOpenEmbedding j) :
    PreservesFiniteLimits (openRestrict (R := k) hj) :=
  preservesFiniteLimits_of_natIso (hj.sheafPullbackIso (ModuleCat.{u} k))

/-- Restriction to an open subspace preserves finite colimits. -/
theorem openRestrict_preservesFiniteColimits (hj : IsOpenEmbedding j) :
    PreservesFiniteColimits (openRestrict (R := k) hj) :=
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} k)
    j).leftAdjoint_preservesColimits.{0, 0}
  have : PreservesFiniteColimits (TopCat.Sheaf.pullback (ModuleCat.{u} k) j) := inferInstance
  preservesFiniteColimits_of_natIso (hj.sheafPullbackIso (ModuleCat.{u} k))

/-- Restriction to an open subspace preserves quasi-isomorphisms. -/
theorem quasiIso_openRestrict (hj : IsOpenEmbedding j)
    {K L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) X) ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (((openRestrict (R := k) hj).mapHomologicalComplex (ComplexShape.up ℤ)).map f) := by
  have := openRestrict_preservesFiniteLimits (k := k) hj
  have := openRestrict_preservesFiniteColimits (k := k) hj
  have : (openRestrict (R := k) hj).PreservesHomology :=
    { preservesKernels := fun _ _ => inferInstance
      preservesCokernels := fun _ _ => inferInstance }
  infer_instance

/-- Restriction to an open subspace preserves injective sheaves. -/
theorem injective_openRestrict (hj : IsOpenEmbedding j)
    (F : TopCat.Sheaf (ModuleCat.{u} k) X) [Injective F] :
    Injective ((openRestrict (R := k) hj).obj F) :=
  Injective.injective_of_adjoint (extendByZeroRestrictAdjunction hj) F

/-- The open image of a piece. -/
abbrev pieceOpens (hj : IsOpenEmbedding j) : Opens X :=
  hj.functor.obj ⊤

variable (k) in
/-- Restriction of global sections to a piece. -/
def sectionsPieceRes (hj : IsOpenEmbedding j) :
    globalSections k X ⟶ openRestrict hj ⋙ globalSections k Y where
  app F := F.obj.map (homOfLE (le_top : pieceOpens hj ≤ ⊤)).op
  naturality _ _ φ := (φ.hom.naturality _).symm

variable {ι : Type*} {Z : ι → TopCat.{u}} {e : ∀ i, Z i ⟶ X} (he : ∀ i, IsOpenEmbedding (e i))

/-- Two different pieces have empty intersection. -/
theorem pieceOpens_inf_eq_bot
    (hd : Pairwise fun a b => Disjoint (Set.range (e a)) (Set.range (e b))) {a b : ι}
    (hab : a ≠ b) : pieceOpens (he a) ⊓ pieceOpens (he b) = ⊥ := by
  refine le_bot_iff.1 fun x hx => ?_
  obtain ⟨⟨y, -, hy⟩, ⟨z, -, hz⟩⟩ := hx
  exact ((hd hab).le_bot ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ : _)

/-- The pieces cover. -/
theorem le_iSup_pieceOpens (hc : ∀ x, ∃ i, x ∈ Set.range (e i)) :
    (⊤ : Opens X) ≤ ⨆ i, pieceOpens (he i) := fun x _ => by
  obtain ⟨i, y, rfl⟩ := hc x
  exact Opens.mem_iSup.2 ⟨i, y, trivial, rfl⟩

variable (hd : Pairwise fun a b => Disjoint (Set.range (e a)) (Set.range (e b)))
  (hc : ∀ x, ∃ i, x ∈ Set.range (e i))
include hd hc

/-- A section on a piece is the restriction of a unique global section vanishing on the others. -/
theorem existsUnique_sectionsExtension [DecidableEq ι] (F : TopCat.Sheaf (ModuleCat.{u} k) X)
    (i : ι) (s : F.obj.obj (op (pieceOpens (he i)))) :
    ∃! t : F.obj.obj (op ⊤), ∀ a, F.obj.map (homOfLE le_top).op t =
      Pi.single (M := fun a => F.obj.obj (op (pieceOpens (he a)))) i s a := by
  refine F.existsUnique_gluing' (fun a => pieceOpens (he a)) ⊤ (fun a => homOfLE le_top)
    (le_iSup_pieceOpens he hc) _ fun a b => ?_
  rcases eq_or_ne a b with rfl | hab
  · rfl
  · have : Subsingleton (F.obj.obj (op (pieceOpens (he a) ⊓ pieceOpens (he b)))) := by
      rw [pieceOpens_inf_eq_bot he hd hab]
      exact ModuleCat.subsingleton_of_isZero (F.isTerminalOfEmpty).isZero
    exact Subsingleton.elim _ _

open scoped Classical in
/-- Sections over a piece extended by zero, as a map. -/
def sectionsExtension (F : TopCat.Sheaf (ModuleCat.{u} k) X) (i : ι) :
    F.obj.obj (op (pieceOpens (he i))) →ₗ[k] F.obj.obj (op ⊤) where
  toFun s := (existsUnique_sectionsExtension he hd hc F i s).choose
  map_add' s t := ((existsUnique_sectionsExtension he hd hc F i (s + t)).choose_spec.2 _
    fun a => by
      rw [map_add, (existsUnique_sectionsExtension he hd hc F i s).choose_spec.1 a,
        (existsUnique_sectionsExtension he hd hc F i t).choose_spec.1 a, ← Pi.add_apply,
        ← Pi.single_add]).symm
  map_smul' c s := ((existsUnique_sectionsExtension he hd hc F i (c • s)).choose_spec.2 _
    fun a => by
      rw [RingHom.id_apply, map_smul,
        (existsUnique_sectionsExtension he hd hc F i s).choose_spec.1 a, Pi.single_smul,
        Pi.smul_apply]).symm

open scoped Classical in
/-- The extension by zero restricts to the section on its piece and to zero on the others. -/
theorem map_sectionsExtension (F : TopCat.Sheaf (ModuleCat.{u} k) X) (i a : ι)
    (s : F.obj.obj (op (pieceOpens (he i)))) :
    F.obj.map (homOfLE (le_top : pieceOpens (he a) ≤ ⊤)).op (sectionsExtension he hd hc F i s) =
      Pi.single (M := fun a => F.obj.obj (op (pieceOpens (he a)))) i s a :=
  (existsUnique_sectionsExtension he hd hc F i s).choose_spec.1 a

variable (k) in
open scoped Classical in
/-- Sections over a piece extended by zero. -/
def sectionsPieceIncl (i : ι) :
    openRestrict (R := k) (he i) ⋙ globalSections k (Z i) ⟶ globalSections k X where
  app F := ModuleCat.ofHom (sectionsExtension he hd hc F i)
  naturality F F' φ := ModuleCat.hom_ext (LinearMap.ext fun s => by
    refine (existsUnique_sectionsExtension he hd hc F' i _).choose_spec.2 _ ?_ |>.symm
    intro a
    refine (ConcreteCategory.congr_hom (φ.hom.naturality (homOfLE le_top).op)
      (sectionsExtension he hd hc F i s)).symm.trans ?_
    refine (congrArg (φ.hom.app (op (pieceOpens (he a))))
      (map_sectionsExtension he hd hc F i a s)).trans ?_
    rcases eq_or_ne a i with rfl | hai
    · exact (congrArg (φ.hom.app (op (pieceOpens (he a))))
          (Pi.single_eq_same (M := fun b => F.obj.obj (op (pieceOpens (he b)))) a s)).trans
        (Pi.single_eq_same (M := fun b => F'.obj.obj (op (pieceOpens (he b)))) a
          (φ.hom.app (op (pieceOpens (he a))) s)).symm
    · exact ((congrArg (φ.hom.app (op (pieceOpens (he a))))
          (Pi.single_eq_of_ne (M := fun b => F.obj.obj (op (pieceOpens (he b)))) hai s)).trans
        (map_zero (φ.hom.app (op (pieceOpens (he a)))).hom)).trans
        (Pi.single_eq_of_ne (M := fun b => F'.obj.obj (op (pieceOpens (he b)))) hai
          (φ.hom.app (op (pieceOpens (he i))) s)).symm)

open scoped Classical in
/-- Extension by zero followed by restriction to the same piece is the identity. -/
theorem sectionsPieceIncl_res_self (i : ι) (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    (sectionsPieceIncl k he hd hc i).app F ≫ (sectionsPieceRes k (he i)).app F = 𝟙 _ :=
  ModuleCat.hom_ext (LinearMap.ext fun s =>
    (map_sectionsExtension he hd hc F i i s).trans (Pi.single_eq_same _ _))

open scoped Classical in
/-- Extension by zero followed by restriction to another piece is zero. -/
theorem sectionsPieceIncl_res_of_ne {i a : ι} (h : a ≠ i)
    (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    (sectionsPieceIncl k he hd hc i).app F ≫ (sectionsPieceRes k (he a)).app F = 0 :=
  ModuleCat.hom_ext (LinearMap.ext fun s =>
    (map_sectionsExtension he hd hc F i a s).trans (Pi.single_eq_of_ne h _))

open scoped Classical in
/-- Sections are the sums of the extensions of their restrictions. -/
theorem sum_res_incl [Fintype ι] (F : TopCat.Sheaf (ModuleCat.{u} k) X) :
    ∑ i, (sectionsPieceRes k (he i)).app F ≫ (sectionsPieceIncl k he hd hc i).app F = 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun t => ?_)
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  refine F.eq_of_locally_eq' (fun a => pieceOpens (he a)) ⊤ (fun a => homOfLE le_top)
    (le_iSup_pieceOpens he hc) _ _ fun a => ?_
  refine (map_sum (F.obj.map (homOfLE (le_top : pieceOpens (he a) ≤ ⊤)).op).hom _ _).trans ?_
  refine (Finset.sum_eq_single a ?_ fun h => absurd (Finset.mem_univ a) h).trans ?_
  · exact fun b _ hb => (map_sectionsExtension he hd hc F b a _).trans
      (Pi.single_eq_of_ne (Ne.symm hb) _)
  · exact (map_sectionsExtension he hd hc F a a _).trans (Pi.single_eq_same _ _)

variable [Finite ι]

/-- **Hypercohomology over a finite decomposition into open pieces is the product of the
hypercohomologies of the pieces.** -/
theorem nonempty_hypercohomology_linearEquiv_pi
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) (n : ℤ) :
    Nonempty ((hypercohomology k X n).obj K ≃ₗ[k] ∀ i, (hypercohomology k (Z i) n).obj
      ((openRestrict (R := k) (he i)).mapCochainComplexPlus.obj K)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨L, hL, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  have hfi : QuasiIso f.hom := hf
  let J := ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)
  let Γ := (globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)
  let Ψ (i : ι) := (openRestrict (R := k) (he i) ⋙ globalSections k (Z i)).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let p (i : ι) : (Γ.obj J.obj).homology n ⟶ ((Ψ i).obj J.obj).homology n :=
    HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex (sectionsPieceRes k (he i)) _).app J.obj) n
  let s (i : ι) : ((Ψ i).obj J.obj).homology n ⟶ (Γ.obj J.obj).homology n :=
    HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex (sectionsPieceIncl k he hd hc i) _).app J.obj) n
  have hsp : ∀ i, s i ≫ p i = 𝟙 _ := fun i => by
    rw [← HomologicalComplex.homologyMap_comp]
    refine Eq.trans (congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_)
      (HomologicalComplex.homologyMap_id _ n)
    exact HomologicalComplex.Hom.ext (funext fun m => sectionsPieceIncl_res_self he hd hc i _)
  have hsp' : ∀ i a, a ≠ i → s i ≫ p a = 0 := fun i a h => by
    rw [← HomologicalComplex.homologyMap_comp]
    refine Eq.trans (congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_)
      (HomologicalComplex.homologyMap_zero _ _ n)
    exact HomologicalComplex.Hom.ext (funext fun m => sectionsPieceIncl_res_of_ne he hd hc h _)
  have hps : ∑ i, p i ≫ s i = 𝟙 _ := by
    simp only [p, s, ← HomologicalComplex.homologyMap_comp]
    refine ((HomologicalComplex.homologyFunctor _ _ n).map_sum _ _).symm.trans
      (Eq.trans (congrArg (fun φ => HomologicalComplex.homologyMap φ n) ?_)
        (HomologicalComplex.homologyMap_id _ n))
    ext m : 1
    refine Eq.trans ?_ (sum_res_incl he hd hc (J.obj.X m))
    exact map_sum (AddMonoidHom.mk' (fun φ : Γ.obj J.obj ⟶ Γ.obj J.obj => φ.f m)
      fun _ _ => rfl) _ _
  let E : (Γ.obj J.obj).homology n ≃ₗ[k] ∀ i, ((Ψ i).obj J.obj).homology n :=
    LinearEquiv.ofLinearMap (LinearMap.pi fun i => (p i).hom)
      (∑ i, (s i).hom ∘ₗ LinearMap.proj i)
      (by
        refine LinearMap.ext fun w => funext fun a => ?_
        simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
          LinearMap.proj_apply, map_sum, LinearMap.id_apply]
        rw [Finset.sum_eq_single a]
        · exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (hsp a)) (w a)
        · exact fun b _ hb => LinearMap.congr_fun
            (congrArg ModuleCat.Hom.hom (hsp' b a (Ne.symm hb))) (w b)
        · exact fun h => absurd (Finset.mem_univ a) h)
      (by
        refine LinearMap.ext fun v => ?_
        simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
          LinearMap.pi_apply]
        have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hps) v
        simpa [ModuleCat.hom_sum, LinearMap.sum_apply] using h)
  have := isIso_hypercohomology_map_of_quasiIso (k := k) n f hfi
  obtain ⟨eX⟩ := nonempty_hypercohomologyIso_of_injective (k := k) n L
  have piece : ∀ i, Nonempty ((hypercohomology k (Z i) n).obj
      ((openRestrict (R := k) (he i)).mapCochainComplexPlus.obj K) ≅
        ((Ψ i).obj J.obj).homology n) := fun i => by
    let R := (openRestrict (R := k) (he i)).mapCochainComplexPlus
    have := isIso_hypercohomology_map_of_quasiIso (k := k) n (R.map f)
      (quasiIso_openRestrict (he i) f.hom)
    obtain ⟨e'⟩ := nonempty_hypercohomologyIso_of_isAcyclicClass isAcyclicClass_isFlasque (R.obj J)
      (fun m =>
        have : Injective ((R.obj J).obj.X m) :=
          @injective_openRestrict k _ _ _ _ (he i) _ (L.obj.X m).property
        (isAcyclicClass_isFlasque (k := k) (X := Z i)).of_injective _) n
    exact ⟨asIso ((hypercohomology k (Z i) n).map (R.map f)) ≪≫ e'⟩
  exact ⟨((asIso ((hypercohomology k X n).map f) ≪≫ eX).toLinearEquiv.trans E).trans
    (LinearEquiv.piCongrRight fun i => (piece i).some.symm.toLinearEquiv)⟩

/-- With one-dimensional pieces the hypercohomology is finite of dimension the number of
pieces. -/
theorem finite_finrank_hypercohomology_eq_card [StrongRankCondition k]
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)) (n : ℤ)
    (h : ∀ i, Nonempty ((hypercohomology k (Z i) n).obj
      ((openRestrict (R := k) (he i)).mapCochainComplexPlus.obj K) ≃ₗ[k] k)) :
    Module.Finite k ((hypercohomology k X n).obj K) ∧
      Module.finrank k ((hypercohomology k X n).obj K) = Nat.card ι := by
  have := Fintype.ofFinite ι
  obtain ⟨E⟩ := nonempty_hypercohomology_linearEquiv_pi he hd hc K n
  let E' := E.trans (LinearEquiv.piCongrRight fun i => (h i).some)
  exact ⟨Module.Finite.equiv E'.symm,
    (E'.finrank_eq.trans (Module.finrank_pi k)).trans Nat.card_eq_fintype_card.symm⟩

end FarTopology.SkeinFloer

end
