import Canon.Lemmas.MainEquivalence.Isogeny.InducedGlobalMaps
import Canon.Lemmas.MainEquivalence.Isogeny.OuterMaps
import Canon.Lemmas.MainEquivalence.Isogeny.RootedGlobalChains

/-!
# Maps of induced chains on the curve and parts of the chains

Let a part of a chain of modifications on the curve have all its labels and the same algebra.  Over
a reduced algebra a map of the chains induced along an isogeny comes from a map of the given chains
as soon as it does so on this part: off all labels the two have the same bundle.

## Main results

* `MainEquivalence.InducedGlobalBundles.exists_map_eq_of_part`,
  `MainEquivalence.eq_of_comp_globalPart`
* `MainEquivalence.exists_rootedGlobalFunctor_map_eq`: the same for chains with roots.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsStatement.ModuleOperation (labelMap)
open SatakeTheory.MainEquivalence (isogenyHom)
open SatakeTheory.Tori (bunHopfMap)

namespace MainEquivalence

/-- Where all labels are removed the node of a part with all labels is that of the whole. -/
theorem lift_wholeNode_le {ρ σ : ModuleOperation.{w}} {o : ρ ⟶ σ}
    (hl : Function.Surjective (labelMap o)) :
    (wholeNode σ).lift o ≤ wholeNode ρ ∧ wholeNode ρ ≤ (wholeNode σ).lift o := by
  have hs : labelMap o '' Set.univ = Set.univ := Set.image_univ.trans hl.range_eq
  exact ⟨le_wholeNode _, hs.ge, fun _ _ _ _ => hs.ge (Set.mem_univ _)⟩

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}

/-- Equal maps of chains on the curve have equal maps of bundles. -/
theorem globalTorsor_comp_restrict [IsProper X.hom] {A B : GlobalChain.{u, w} X (hopfGroup k H₁)}
    {f g : GlobalChain.Hom A B} (h : f = g) (n : GlobalNode B.operation)
    {a : GlobalNode A.operation} (hf : a ≤ n.lift f.operation) (hg : a ≤ n.lift g.operation) :
    (f.torsor n).hom ≫ (A.restrict hf).hom = (g.torsor n).hom ≫ (A.restrict hg).hom := by
  subst h
  rfl

variable [IsSmoothProjectiveCurve X.hom] {A B B' : GlobalChain.{u, w} X (hopfGroup k H₁)}
  {t : GlobalChain.Hom B B'} [IsIso t.map]

namespace InducedGlobalBundles

variable {T : InducedGlobalBundles φ A} {S : InducedGlobalBundles φ B}
  {S' : InducedGlobalBundles φ B'} {g : GlobalChain.Hom T.chain S.chain}

/-- A map of a chain to a part of another gives one of the bundles at the nodes of the part. -/
theorem exists_nodeMap_of_part {c : GlobalChain.Hom A B'} {n : GlobalNode B'.operation}
    {m : GlobalNode B.operation} (h₁ : n.lift t.operation ≤ m)
    (h₃ : m.lift g.operation ≤ n.lift c.operation) (hm : c.map = g.map ≫ t.map) :
    ∃ top : NodeMap T S g m, ∃ v : (B.torsor (n.lift t.operation)).tot ⟶ (B'.torsor n).tot,
      v ≫ (t.torsor n).hom = 𝟙 _ ∧ (t.torsor n).hom ≫ v = 𝟙 _ ∧
        top.hom = (B.restrict h₁).hom ≫ v ≫ (c.torsor n).hom ≫ (A.restrict h₃).hom := by
  have := isIso_liftDomain t.operation t.map t.points_eq n
  have := isIso_torsor_hom (A := B) (B := B') t n
  let L := GlobalChain.liftDomain t.operation t.map t.points_eq n
  let v := (t.torsor n).lift (MapOver.idMap (B.torsor (n.lift t.operation)) rfl) (inv L)
    (IsIso.inv_hom_id L)
  have hv : v.hom ≫ (t.torsor n).hom = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  refine ⟨(B.restrict h₁).compOver (v.compOver ((c.torsor n).compOver (A.restrict h₃) rfl) rfl) ?_,
    v.hom, hv, (cancel_mono (t.torsor n).hom).1 (by
      rw [Category.assoc, hv, Category.comp_id, Category.id_comp]), rfl⟩
  have hL : inv L ≫ domainι B'.points n ≫ X ◁ testHom t.map = domainι B.points _ :=
    (congrArg (inv L ≫ ·) (GlobalNode.domainHom_ι B.points _ _ _ _).symm).trans
      (IsIso.inv_hom_id_assoc L _)
  refine graphsComplement.hom_ext ?_
  change (_ ≫ inv L ≫ _ ≫ _) ≫ _ = _
  simp only [Category.assoc, restrictDomain_domainι]
  rw [GlobalChain.liftDomain, GlobalNode.domainHom_ι, GlobalChain.liftDomain,
    GlobalNode.domainHom_ι, hm, PuncturedDiscData.testHom_comp, MonoidalCategory.whiskerLeft_comp,
    reassoc_of% hL, ← Category.assoc, restrictDomain_domainι]

variable [IsAlgClosed k] (hl : Function.Surjective (labelMap t.operation))

include hl

/-- **A map of induced chains on the curve comes from the chains**, over a reduced algebra, if it
does so on a part with all labels. -/
theorem exists_map_eq_of_part [Algebra.FiniteType k H₂] [Algebra.Smooth k H₁]
    (hφ : IsIntegralHom (isogenyHom φ).left) [_root_.IsReduced B.algebra]
    {c : GlobalChain.Hom A B'} (h : map T S' c = g.comp (map S S' t)) :
    ∃ f : GlobalChain.Hom A B, map T S f = g ∧ f.comp t = c := by
  have ho : c.operation = g.operation ≫ t.operation := congrArg GlobalChain.Hom.operation h
  have hm : c.map = g.map ≫ t.map := congrArg GlobalChain.Hom.map h
  let n := wholeNode B'.operation
  obtain ⟨h₁, h₂⟩ := lift_wholeNode_le hl
  have hc : n.lift c.operation = (n.lift t.operation).lift g.operation := by
    rw [ho]
    exact n.lift_comp _ _
  have h₃ : (wholeNode B.operation).lift g.operation ≤ n.lift c.operation :=
    (GlobalNode.lift_monotone g.operation h₂).trans hc.ge
  obtain ⟨top, v, hv, hv', ht⟩ := exists_nodeMap_of_part (T := T) (S := S) (c := c) h₁ h₃ hm
  have htop : IsOver T S g top := by
    rw [IsOver, ht]
    exact comp_eq_comp_of_section (T.restrict_along h₃) (along_mapTorsor T S' c n)
      ((globalTorsor_comp_restrict h n h₃ (h₃.trans (congrArg n.lift ho).le)).trans
        (GlobalChain.comp_restrict (A := T.chain) _ _ _)) (along_mapTorsor S S' t n) hv
          (S.restrict_along h₁) (g.naturality h₁) ((T.restrict_trans _ _).trans (T.restrict_refl _))
  obtain ⟨f, rfl, hf⟩ := exists_map_eq_of_top hφ htop
  refine ⟨f, rfl, globalHom_ext ho.symm hm.symm
    ((GlobalChain.comp_restrict _ _ _).trans (comp_comp_eq_of_section
      ((B.restrict_trans h₁ h₂).trans (B.restrict_refl _)) (f.naturality h₁)
        ((GlobalChain.comp_restrict_self _ le_rfl).symm.trans ((hf le_rfl).trans ht)) hv' ?_))⟩
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (A.restrict_trans _ h₃)).trans
    ((A.restrict_trans _ _).trans (A.restrict_refl _)))

end InducedGlobalBundles

/-- A map of chains on the curve is determined on a part with all labels. -/
theorem eq_of_comp_globalPart [IsAlgClosed k] (hl : Function.Surjective (labelMap t.operation))
    {f f' : GlobalChain.Hom A B} (ho : f.operation = f'.operation) (hm : f.map = f'.map)
    (h : f.comp t = f'.comp t) : f = f' := by
  obtain ⟨o, m, hp, r, hr⟩ := f
  obtain ⟨o', m', hp', r', hr'⟩ := f'
  dsimp only at ho hm
  subst ho hm
  let n := wholeNode B'.operation
  obtain ⟨h₁, h₂⟩ := lift_wholeNode_le hl
  have := isIso_torsor_hom (A := B) (B := B') t n
  have hle := (GlobalNode.lift_comp o t.operation n).le
  have hle' := (GlobalNode.lift_comp o t.operation n).ge
  have key (x : (B.torsor (n.lift t.operation)).tot ⟶
      (A.torsor ((n.lift t.operation).lift o)).tot) :
      (((t.torsor n).hom ≫ x) ≫ (A.restrict hle).hom) ≫ (A.restrict hle').hom =
        (t.torsor n).hom ≫ x :=
    (GlobalChain.comp_restrict _ _ _).trans (GlobalChain.comp_restrict_self _ _)
  have e : (r (n.lift t.operation)).hom = (r' (n.lift t.operation)).hom :=
    (cancel_epi (t.torsor n).hom).1 ((key _).symm.trans
      ((globalTorsor_comp_restrict h n hle' hle').trans (key _)))
  have hb : (B.restrict h₁).hom ≫ (B.restrict h₂).hom = 𝟙 _ :=
    (B.restrict_trans h₂ h₁).trans (B.restrict_refl _)
  have e' := (hr h₂).trans ((congrArg (· ≫ _) e).trans (hr' h₂).symm)
  refine globalHom_ext rfl rfl ((GlobalChain.comp_restrict_self _ _).trans ?_)
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hb.symm).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hb).trans (Category.id_comp _))))))

section Rooted

variable [Algebra.FiniteType k H₂] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ)))

section Map

variable {a b : RootedGlobalChain.{u, w} L₁} {T : InducedGlobalBundles φ a.chain}
  {S : InducedGlobalBundles φ b.chain}

/-- **A map of induced chains with roots comes from the chains** if its map of chains does. -/
theorem exists_rootedGlobalHom_eq {f : GlobalChain.Hom a.chain b.chain}
    {g : RootedGlobalChain.Hom (rootedGlobalChain i T) (rootedGlobalChain i S)}
    (h : T.map S f = g.chain) :
    ∃ m : RootedGlobalChain.Hom a b, m.chain = f ∧ rootedGlobalMap i T S m = g := by
  obtain ⟨c, r, hr⟩ := g
  dsimp only at h
  subst h
  let g : RootedGlobalChain.Hom (rootedGlobalChain i T) (rootedGlobalChain i S) :=
    ⟨T.map S f, r, hr⟩
  let m : RootedGlobalChain.Hom a b :=
    { chain := f
      root := fun {_ c} h =>
        { point := GlobalChain.cutMap f (congrArg Subtype.val h).le
          root := (r h).root
          root_smul := fun s x => (g.rootMap h).map_smulₛₗ s x
          span_range_root := (r h).span_range_root
          map_square := fun x y => (S.cutLine i c).injective
            ((T.map_cutLine S i f (congrArg Subtype.val h).le _).symm.trans
              (g.square_rootMap h (congrArg Subtype.val h).le x y)) }
      root_point := fun _ => rfl }
  exact ⟨m, rfl, RootedGlobalChain.Hom.ext' rfl fun _ _ => rfl⟩

/-- Maps of chains with roots are determined by the maps of chains and of the induced chains. -/
theorem rootedGlobalHom_eq_of_map {m m' : RootedGlobalChain.Hom a b} (h : m.chain = m'.chain)
    (h' : rootedGlobalMap i T S m = rootedGlobalMap i T S m') : m = m' := by
  obtain ⟨c, r, hr⟩ := m
  obtain ⟨c', r', hr'⟩ := m'
  dsimp only at h
  subst h
  refine RootedGlobalChain.Hom.ext' rfl fun {D c} e _ => ?_
  have h₁ := eq_of_heq (RootedGlobalChain.Hom.mk.inj h').2
  exact (SquareRootPoint.Hom.mk.inj (congrFun (congrFun (congrFun h₁ D) c) e)).2

end Map

variable [IsAlgClosed k] {a b b' : RootedGlobalChain.{u, w} L₁} {t : b ⟶ b'}
  [IsIso (RootedGlobalChain.Hom.chain t).map]
  (hl : Function.Surjective (labelMap (RootedGlobalChain.Hom.chain t).operation))

include hl

/-- **A map of induced chains with roots comes from the chains**, over a reduced algebra, if it does
so on a part with all labels. -/
theorem exists_rootedGlobalFunctor_map_eq [Algebra.Smooth k H₁]
    (hi : IsIntegralHom (isogenyHom φ).left) [_root_.IsReduced b.chain.algebra] {c : a ⟶ b'}
    {g : (rootedGlobalFunctor X i).obj a ⟶ (rootedGlobalFunctor X i).obj b}
    (h : (rootedGlobalFunctor X i).map c = g ≫ (rootedGlobalFunctor X i).map t) :
    ∃ f : a ⟶ b, (rootedGlobalFunctor X i).map f = g ∧ f ≫ t = c := by
  obtain ⟨f, hf, hc⟩ := InducedGlobalBundles.exists_map_eq_of_part (T := inducedGlobal φ a.chain)
    (S := inducedGlobal φ b.chain) (S' := inducedGlobal φ b'.chain) hl hi
    (congrArg RootedGlobalChain.Hom.chain h)
  obtain ⟨m, rfl, hm⟩ := exists_rootedGlobalHom_eq i hf
  refine ⟨m, hm, rootedGlobalHom_eq_of_map i (T := inducedGlobal φ a.chain)
    (S := inducedGlobal φ b'.chain) hc ?_⟩
  exact ((rootedGlobalFunctor X i).map_comp m t).trans ((congrArg (· ≫ _) hm).trans h.symm)

/-- A map of chains with roots is determined by the map of induced chains and on a part with all
labels. -/
theorem eq_of_rootedGlobalFunctor_map_eq {f f' : a ⟶ b}
    (h : (rootedGlobalFunctor X i).map f = (rootedGlobalFunctor X i).map f') (h' : f ≫ t = f' ≫ t) :
    f = f' :=
  rootedGlobalHom_eq_of_map i (eq_of_comp_globalPart hl
    (congrArg (fun m : (rootedGlobalFunctor X i).obj a ⟶ (rootedGlobalFunctor X i).obj b =>
      (RootedGlobalChain.Hom.chain m).operation) h)
    (congrArg (fun m : (rootedGlobalFunctor X i).obj a ⟶ (rootedGlobalFunctor X i).obj b =>
      (RootedGlobalChain.Hom.chain m).map) h)
    (congrArg RootedGlobalChain.Hom.chain h')) h

end Rooted

end MainEquivalence
