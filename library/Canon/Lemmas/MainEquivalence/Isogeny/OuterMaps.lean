import Canon.Lemmas.LanglandsSpectral.HK.Segal.DiscLifts
import Canon.Lemmas.MainEquivalence.Isogeny.InducedChainMaps
import Canon.Lemmas.MainEquivalence.Isogeny.InducedRootedMaps

/-!
# Maps of induced chains and parts of the chains

Let a part of a chain of modifications have all its labels and the same algebra.  Over a reduced
algebra a map of the chains induced along an isogeny comes from a map of the given chains as soon as
it does so on this part: where all points are removed the two have the same bundle.

## Main results

* `MainEquivalence.InducedBundles.exists_map_eq_of_part`, `MainEquivalence.eq_of_comp_part`
* `MainEquivalence.exists_rootedFunctor_map_eq`, `MainEquivalence.eq_of_rootedFunctor_map_eq`: the
  same for points with roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.Hecke (topNode chainHom_ext_top)
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

/-- The composites along a diagram with a section of one of its maps agree. -/
theorem comp_eq_comp_of_section {C : Type*} [Category C] {b₀ b₁ b' a' a₀ e₀ e₁ e' d' d₀ d₁ : C}
    {a : b₀ ⟶ b₁} {v : b₁ ⟶ b'} {t : b' ⟶ b₁} {c : b' ⟶ a'} {A : a' ⟶ a₀} {τ : a₀ ⟶ d₀}
    {τ' : a' ⟶ d'} {R : d' ⟶ d₀} {s' : b' ⟶ e'} {K : e' ⟶ d'} {T : e' ⟶ e₁} {g₁ : e₁ ⟶ d₁}
    {Q : d₁ ⟶ d₀} {s₁ : b₁ ⟶ e₁} {s : b₀ ⟶ e₀} {r : e₀ ⟶ e₁} {g₀ : e₀ ⟶ d₀} {Q' : d₀ ⟶ d₁}
    (h₁ : A ≫ τ = τ' ≫ R) (h₂ : s' ≫ K = c ≫ τ') (h₃ : K ≫ R = (T ≫ g₁) ≫ Q)
    (h₄ : s' ≫ T = t ≫ s₁) (h₅ : v ≫ t = 𝟙 _) (h₆ : a ≫ s₁ = s ≫ r) (h₇ : r ≫ g₁ = g₀ ≫ Q')
    (h₈ : Q' ≫ Q = 𝟙 _) : (a ≫ v ≫ c ≫ A) ≫ τ = s ≫ g₀ := by
  have h₃' : K ≫ R = T ≫ g₁ ≫ Q := h₃.trans (Category.assoc _ _ _)
  simp only [Category.assoc]
  rw [h₁, ← reassoc_of% h₂, h₃', reassoc_of% h₄, reassoc_of% h₅, reassoc_of% h₆, reassoc_of% h₇, h₈,
    Category.comp_id]

/-- A map that agrees with another after an isomorphism agrees with it. -/
theorem comp_comp_eq_of_section {C : Type*} [Category C] {b₀ b₁ b' a' a₀ a₁ : C} {a : b₀ ⟶ b₁}
    {b : b₁ ⟶ b₀} {v : b₁ ⟶ b'} {t : b' ⟶ b₁} {c : b' ⟶ a'} {A : a' ⟶ a₀} {f₀ : b₀ ⟶ a₀}
    {f₁ : b₁ ⟶ a₁} {R : a₀ ⟶ a₁} {Q : a₁ ⟶ a'} (h₁ : b ≫ a = 𝟙 _) (h₂ : a ≫ f₁ = f₀ ≫ R)
    (h₃ : f₀ = a ≫ v ≫ c ≫ A) (h₄ : t ≫ v = 𝟙 _) (h₅ : A ≫ R ≫ Q = 𝟙 _) : (t ≫ f₁) ≫ Q = c := by
  have h : f₁ = v ≫ c ≫ A ≫ R := by
    rw [← Category.id_comp f₁, ← h₁, Category.assoc, h₂, h₃]
    simp only [Category.assoc]
    rw [reassoc_of% h₁]
  rw [h]
  simp only [Category.assoc]
  rw [reassoc_of% h₄, h₅, Category.comp_id]

/-- Where all labels are removed the node of a part with all labels is that of the whole. -/
theorem lift_topNode_le {ρ σ : FactorisationOperation.{w}} {o : ρ ⟶ σ}
    (hl : Function.Surjective (labelMap o)) (hσ : (colour σ).isHecke = true)
    (hρ : (colour ρ).isHecke = true) :
    (topNode hσ).lift o ≤ topNode hρ ∧ topNode hρ ≤ (topNode hσ).lift o := by
  have hs : labelMap o '' Set.univ = Set.univ := Set.image_univ.trans hl.range_eq
  exact ⟨⟨hs.ge, fun _ _ _ => Set.mem_univ _, fun _ _ _ _ _ => Set.mem_univ _⟩,
    ⟨Set.subset_univ _, fun _ _ _ => hs.ge (Set.mem_univ _),
      fun _ _ _ _ _ => hs.ge (Set.mem_univ _)⟩⟩

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}

/-- Equal maps of chains have equal maps of bundles. -/
theorem torsor_comp_restrict [IsProper X.hom] {A B : ChainPoint.{u, w} X (hopfGroup k H₁)}
    {f g : ChainPoint.Hom A B} (h : f = g) (n : ChainNode B.operation) {a : ChainNode A.operation}
    (hf : a ≤ n.lift f.operation) (hg : a ≤ n.lift g.operation) :
    (f.torsor n).hom ≫ (A.restrict hf).hom = (g.torsor n).hom ≫ (A.restrict hg).hom := by
  subst h
  rfl

variable [IsSmoothProjectiveCurve X.hom]

section Chains

variable {A B B' : ChainPoint.{u, w} X (hopfGroup k H₁)} {t : ChainPoint.Hom B B'} [IsIso t.map]

namespace InducedBundles

variable {T : InducedBundles φ A} {S : InducedBundles φ B} {S' : InducedBundles φ B'}
  {g : ChainPoint.Hom T.chain S.chain}

/-- The bundle at the lift of a node of a part maps back to the one at the node. -/
theorem exists_section (n : ChainNode B'.operation)
    {L : n.disc B'.points ⟶ (n.lift t.operation).disc B.points} (hL : t.map ≫ L.map = 𝟙 _) :
    ∃ v : MapOver (functionsTestHom X L) (B.torsor (n.lift t.operation)) (B'.torsor n),
      v.hom ≫ (t.torsor n).hom = 𝟙 _ ∧ (t.torsor n).hom ≫ v.hom = 𝟙 _ := by
  have := isIso_chainTorsor_hom t n
  let v := (t.torsor n).lift (MapOver.idMap (B.torsor (n.lift t.operation)) rfl)
    (functionsTestHom X L) ((ChainPoint.functionsTestHom_comp _ _ (𝟙 _) hL).trans (by
      rw [functionsTestHom, CategoryTheory.Functor.map_id]
      exact PuncturedDiscData.testHom_id _))
  have hv : v.hom ≫ (t.torsor n).hom = 𝟙 _ := MapOver.lift_hom_fst _ _ _ _
  exact ⟨v, hv, (cancel_mono (t.torsor n).hom).1 (by
    rw [Category.assoc, hv, Category.comp_id, Category.id_comp])⟩

/-- A map of a chain to a part of another gives one of the bundles at the nodes of the part. -/
theorem exists_nodeMap_of_part {c : ChainPoint.Hom A B'} {n : ChainNode B'.operation}
    {m : ChainNode B.operation} (h₁ : n.lift t.operation ≤ m)
    (h₃ : m.lift g.operation ≤ n.lift c.operation) (hm : c.map = g.map ≫ t.map) :
    ∃ top : NodeMap T S g m, ∃ v : (B.torsor (n.lift t.operation)).tot ⟶ (B'.torsor n).tot,
      v ≫ (t.torsor n).hom = 𝟙 _ ∧ (t.torsor n).hom ≫ v = 𝟙 _ ∧
        top.hom = (B.restrict h₁).hom ≫ v ≫ (c.torsor n).hom ≫ (A.restrict h₃).hom := by
  have := isIso_liftDiscHom t.operation t.map t.points_eq n
  let l := ChainPoint.liftDiscHom t.operation t.map t.points_eq n
  obtain ⟨L, hL⟩ : ∃ L : n.disc B'.points ⟶ (n.lift t.operation).disc B.points,
    t.map ≫ L.map = 𝟙 _ := ⟨inv l, congrArg PuncturedDiscData.Hom.map (IsIso.hom_inv_id l)⟩
  obtain ⟨v, hv, hv'⟩ := exists_section n hL
  let e := v.compOver ((c.torsor n).compOver (A.restrict h₃)
    (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl))
      (ChainPoint.functionsTestHom_comp _ _ (_ ≫ _) rfl)
  refine ⟨(B.restrict h₁).compOver e (ChainPoint.functionsTestHom_comp _ _ _ ?_), v.hom, hv, hv',
    rfl⟩
  change ((𝟙 _ ≫ c.map) ≫ L.map) ≫ 𝟙 _ = g.map
  rw [Category.id_comp, Category.comp_id, hm, Category.assoc, hL, Category.comp_id]

end InducedBundles

variable [IsAlgClosed k] (hl : Function.Surjective (labelMap t.operation))
  (hk : (colour B.operation).isHecke = true → (colour B'.operation).isHecke = true)

include hl hk

/-- **A map of induced chains comes from the chains**, over a reduced algebra, if it does so on a
part with all labels. -/
theorem InducedBundles.exists_map_eq_of_part [Algebra.Smooth k H₁] {T : InducedBundles φ A}
    {S : InducedBundles φ B} {S' : InducedBundles φ B'} {g : ChainPoint.Hom T.chain S.chain}
    (hφ : IsIntegralHom (isogenyHom φ).left) [_root_.IsReduced B.algebra]
    {c : ChainPoint.Hom A B'} (h : map T S' c = g.comp (map S S' t)) :
    ∃ f : ChainPoint.Hom A B, map T S f = g ∧ f.comp t = c := by
  have ho : c.operation = g.operation ≫ t.operation := congrArg ChainPoint.Hom.operation h
  have hm : c.map = g.map ≫ t.map := congrArg ChainPoint.Hom.map h
  by_cases h' : (colour B.operation).isHecke = true
  · let n := topNode (hk h')
    obtain ⟨h₁, h₂⟩ := lift_topNode_le hl (hk h') h'
    have h₃ : (topNode h').lift g.operation ≤ n.lift c.operation :=
      (ChainNode.lift_monotone g.operation h₂).trans
        ((ChainNode.lift_comp_le g.operation t.operation n).2.trans (by rw [ho]))
    obtain ⟨top, v, hv, hv', ht⟩ := exists_nodeMap_of_part (T := T) (S := S) (c := c) h₁ h₃ hm
    have htop : IsOver T S g top := by
      rw [IsOver, ht]
      exact comp_eq_comp_of_section (T.restrict_along h₃) (along_mapTorsor T S' c n)
        ((torsor_comp_restrict h n h₃ (h₃.trans (congrArg (ChainNode.lift · n) ho).le)).trans
          (ChainPoint.comp_restrict (A := T.chain) _ _ _)) (along_mapTorsor S S' t n) hv
            (S.restrict_along h₁) (g.naturality h₁)
              ((T.restrict_trans _ _).trans (T.restrict_refl _))
    obtain ⟨f, rfl, hf⟩ := exists_map_eq_of_top hφ htop
    refine ⟨f, rfl, chainHom_ext_top (hk h') ho.symm hm.symm
      ((ChainPoint.comp_restrict _ _ _).trans (comp_comp_eq_of_section
        ((B.restrict_trans h₁ h₂).trans (B.restrict_refl _)) (f.naturality h₁)
          ((ChainPoint.comp_restrict_self _ le_rfl).symm.trans ((hf le_rfl).trans ht)) hv' ?_))⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (A.restrict_trans _ h₃)).trans
      ((A.restrict_trans _ _).trans (A.restrict_refl _)))
  · have hB (n : ChainNode B.operation) : False := h' n.isHecke
    exact ⟨⟨g.operation, g.map, g.points_eq, fun n => (hB n).elim, fun {n} => (hB n).elim⟩,
      ChainPoint.Hom.ext' rfl rfl fun n => (hB n).elim,
      ChainPoint.Hom.ext' ho.symm hm.symm fun n => (hB (n.lift t.operation)).elim⟩

/-- A map of chains is determined on a part with all labels. -/
theorem eq_of_comp_part {f f' : ChainPoint.Hom A B} (ho : f.operation = f'.operation)
    (hm : f.map = f'.map) (h : f.comp t = f'.comp t) : f = f' := by
  obtain ⟨o, m, hp, r, hr⟩ := f
  obtain ⟨o', m', hp', r', hr'⟩ := f'
  dsimp only at ho hm
  subst ho hm
  by_cases h' : (colour B.operation).isHecke = true
  · let n := topNode (hk h')
    obtain ⟨h₁, h₂⟩ := lift_topNode_le hl (hk h') h'
    have := isIso_chainTorsor_hom t n
    obtain ⟨hle, hle'⟩ := ChainNode.lift_comp_le o t.operation n
    have key (x : (B.torsor (n.lift t.operation)).tot ⟶
        (A.torsor ((n.lift t.operation).lift o)).tot) :
        (((t.torsor n).hom ≫ x) ≫ (A.restrict hle).hom) ≫ (A.restrict hle').hom =
          (t.torsor n).hom ≫ x :=
      (ChainPoint.comp_restrict _ _ _).trans (ChainPoint.comp_restrict_self _ _)
    have e : (r (n.lift t.operation)).hom = (r' (n.lift t.operation)).hom :=
      (cancel_epi (t.torsor n).hom).1 ((key _).symm.trans
        ((torsor_comp_restrict h n hle' hle').trans (key _)))
    have hb : (B.restrict h₁).hom ≫ (B.restrict h₂).hom = 𝟙 _ :=
      (B.restrict_trans h₂ h₁).trans (B.restrict_refl _)
    have e' := (hr h₂).trans ((congrArg (· ≫ _) e).trans (hr' h₂).symm)
    refine chainHom_ext_top h' rfl rfl ((ChainPoint.comp_restrict_self _ _).trans ?_)
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hb.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e').trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hb).trans (Category.id_comp _))))))
  · exact ChainPoint.Hom.ext' rfl rfl fun n => (h' n.isHecke).elim

end Chains

variable [IsAlgClosed k] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
  (hφ : DetTransfer.{u, w} φ) {a b b' : RootedChainPoint.{u, w} k H₁ X}
  {t : b ⟶ b'} [IsIso (RootedChainPoint.Hom.chain t).map]
  (hl : Function.Surjective (labelMap (RootedChainPoint.Hom.chain t).operation))
  (hk : (colour b.chain.operation).isHecke = true → (colour b'.chain.operation).isHecke = true)

include hl hk

/-- **A map of induced points with roots comes from the points**, over a reduced algebra, if it does
so on a part with all labels. -/
theorem exists_rootedFunctor_map_eq [Algebra.Smooth k H₁] (hi : IsIntegralHom (isogenyHom φ).left)
    [_root_.IsReduced b.chain.algebra] {c : a ⟶ b'}
    {g : (rootedFunctor hφ X).obj a ⟶ (rootedFunctor hφ X).obj b}
    (h : (rootedFunctor hφ X).map c = g ≫ (rootedFunctor hφ X).map t) :
    ∃ f : a ⟶ b, (rootedFunctor hφ X).map f = g ∧ f ≫ t = c := by
  obtain ⟨f, hf, hc⟩ := InducedBundles.exists_map_eq_of_part (T := induced φ a.chain)
    (S := induced φ b.chain) (S' := induced φ b'.chain) hl hk hi
    (congrArg RootedChainPoint.Hom.chain h)
  obtain ⟨m, rfl, hm⟩ := exists_rootedMap_eq hφ hf
  refine ⟨m, hm, rootedHom_eq_of_map hφ (T := induced φ a.chain) (S := induced φ b'.chain) hc ?_⟩
  exact ((rootedFunctor hφ X).map_comp m t).trans ((congrArg (· ≫ _) hm).trans h.symm)

/-- A map of points with roots is determined by the map of induced points and on a part with all
labels. -/
theorem eq_of_rootedFunctor_map_eq {f f' : a ⟶ b}
    (h : (rootedFunctor hφ X).map f = (rootedFunctor hφ X).map f') (h' : f ≫ t = f' ≫ t) :
    f = f' :=
  rootedHom_eq_of_map hφ (eq_of_comp_part hl hk
    (congrArg (fun m : (rootedFunctor hφ X).obj a ⟶ (rootedFunctor hφ X).obj b =>
      (RootedChainPoint.Hom.chain m).operation) h)
    (congrArg (fun m : (rootedFunctor hφ X).obj a ⟶ (rootedFunctor hφ X).obj b =>
      (RootedChainPoint.Hom.chain m).map) h)
    (congrArg RootedChainPoint.Hom.chain h')) h

end MainEquivalence
