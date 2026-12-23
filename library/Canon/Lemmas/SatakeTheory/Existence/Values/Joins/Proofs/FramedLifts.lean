import Canon.Lemmas.SatakeTheory.Existence.Framed.KeptFrames
import Canon.Lemmas.SatakeTheory.Existence.Proofs.ReachedMaps
import Canon.Lemmas.SatakeTheory.Existence.Proofs.StratumLift
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.GrassmannianLabels
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.InverseMorphisms
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedGrassmannian

/-!
# Points of the Grassmannian with labels that agree

Let a map from an operation to the identity of a colour of Hecke kind reach all steps and labels.
The points of the Grassmannian whose labels agree and are disjoint as those of the operation are the
chains over it with a frame.

## Main results

* `SatakeTheory.LocalHecke.bijective_map_framedGrassmannian`: maps of chains with a frame.
* `SatakeTheory.LocalHecke.exists_hom_framedGrassmannian`: the points that they reach.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (labelMap labelMap_comp labelMap_id colour)

noncomputable section

namespace SatakeTheory

open FactorisationOperation ChainPoint in
/-- The frames of a part that reaches all labels and keeps the first bundle are those of the whole,
over an isomorphism of algebras. -/
theorem bijective_push_of_surjective {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
    {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B) [IsIso f.map]
    (hl : Function.Surjective (labelMap f.operation)) (hA : IsConnectedHecke A.operation)
    (h : KeepsStart f.operation) : Function.Bijective fun s : StartFrame A => s.push f h := by
  have hd := isIso_pushDiscHom f hl
  refine ⟨fun s s' e => ?_, fun t => ?_⟩
  · refine StartFrame.ext ((cancel_epi (functionsTestHom X (pushDiscHom f (L := Set.univ)
      (L' := Set.univ) (Set.subset_univ _)))).1 ((s.push_hom f h).symm.trans ?_))
    exact (congrArg (fun t => StartFrame.hom t ≫ _) e).trans (s'.push_hom f h)
  · let e := pushTorsor f (h.start_le_lift hA.isHecke)
    refine ⟨⟨hA, inv (functionsTestHom X (pushDiscHom f (L := Set.univ)
      (L' := Set.univ) (Set.subset_univ _))) ≫ t.hom ≫ e.hom, ?_⟩, ?_⟩
    · rw [Category.assoc, Category.assoc, e.isPullback.w, ← Category.assoc t.hom, t.hom_proj,
        Category.id_comp, IsIso.inv_hom_id]
    · refine (StartFrame.eq_push ?_).symm
      rw [IsIso.hom_inv_id_assoc]

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) {n : ℕ} {ρ : FactorisationOperation.{u + 1}}
  {o : ρ ⟶ FactorisationOperation.identity (heckeColour.{u} n)} (ho : KeepsStart o)
  (hr : ReachesSteps o)

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Morphisms of points of the Grassmannian over an identity of algebras. -/
theorem isMapOver_of_grassmannianHom {a b : (grassmannianGerbe k H X n).obj} (φ : a ⟶ b)
    (e : (grassmannianGerbe k H X n).p.obj a = (grassmannianGerbe k H X n).p.obj b)
    (h : (grassmannianGerbe k H X n).p.map φ = eqToHom e) :
    IsMapOver (RootedChainPoint.toBase k H X)
      (𝟙 (FactorisationOperation.identity (heckeColour.{u} n))) φ.hom.hom :=
  ⟨a.obj.operation_eq, b.obj.operation_eq, e, Prod.ext (φ.hom.operation_eq.trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm) h⟩

include hr in
omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Frames along a map of chains over a part that reaches the steps. -/
theorem bijective_push_of_isMapOver (hρ : IsConnectedHecke ρ)
    {a b : RootedChainPoint.{u, u + 1} k H X} {m : a ⟶ b}
    (hm : IsMapOver (RootedChainPoint.toBase k H X) o m)
    (h : KeepsStart (RootedChainPoint.Hom.chain m).operation) :
    Function.Bijective fun s : StartFrame a.chain => s.push (RootedChainPoint.Hom.chain m) h := by
  obtain ⟨ha, hb, hab, e⟩ := hm
  change a.chain.operation = ρ at ha
  change b.chain.operation = _ at hb
  subst ha
  have : IsIso (RootedChainPoint.Hom.chain m).map := by
    rw [show (RootedChainPoint.Hom.chain m).map = eqToHom hab from congrArg Prod.snd e]
    exact (eqToIso hab).isIso_hom
  refine bijective_push_of_surjective _ ?_ hρ h
  have e' : (RootedChainPoint.Hom.chain m).operation = o ≫ eqToHom hb.symm :=
    (congrArg Prod.fst e).trans (Category.id_comp _)
  rw [e']
  refine fun i => ?_
  obtain ⟨j, rfl⟩ := hr.surjective i
  refine ⟨labelMap (eqToHom hb) j, ?_⟩
  rw [labelMap_comp, ← labelMap_comp (eqToHom hb), eqToHom_trans, eqToHom_refl, labelMap_id]

include hr in
/-- Chains with a frame over a part that reaches the steps have the same maps as their images, over
one algebra. -/
theorem existsUnique_hom_of_framedGrassmannian {b b' : (framedChains hL ρ).obj}
    (φ : (framedGrassmannian hL hH ho).obj b ⟶ (framedGrassmannian hL hH ho).obj b')
    (e : (grassmannianGerbe k H X n).p.obj ((framedGrassmannian hL hH ho).obj b) =
      (grassmannianGerbe k H X n).p.obj ((framedGrassmannian hL hH ho).obj b'))
    (h : (grassmannianGerbe k H X n).p.map φ = eqToHom e) :
    ∃! ψ : b ⟶ b', (framedGrassmannian hL hH ho).map ψ = φ := by
  let p := RootedChainPoint.toBase k H X
  have hlift := exists_isHomLift_of_leftFibrations hL
  let t := transportHom p hlift o
  have ht := isMapOver_transportHom hlift o (p := p)
  obtain ⟨χ, ⟨hχ, hχt⟩, hu⟩ := existsUnique_hom_of_reachesSteps hH hr (ht b'.1)
    (((ht b.1).comp (isMapOver_of_grassmannianHom φ e h)).congr (Category.comp_id o))
  have hk : ∀ c, KeepsStart (RootedChainPoint.Hom.chain (t c)).operation := fun c =>
    keepsStart_of_isMapOver ho (ht c)
  obtain ⟨_, _, hab, e'⟩ := id hχ
  let χ' : b.1 ⟶ b'.1 := ⟨χ, IsHomLift.of_fac' _ _ _ b.1.2 b'.1.2 ((congrArg Prod.fst e').trans
    ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (by simp)))⟩
  have hχk := keepsStart_of_fiber hL χ' b.2.isConnected.isHecke
  have hρ : IsConnectedHecke ρ := by
    have h₁ : b.1.1.chain.operation = ρ := b.1.2
    exact h₁ ▸ b.2.isConnected
  have hφ := isMapOver_of_grassmannianHom φ e h
  have hφk : KeepsStart (RootedChainPoint.Hom.chain φ.hom.hom).operation :=
    keepsStart_of_isMapOver (keepsStart_id rfl) hφ
  have key : (b.2.push _ (hk b.1)).push _ hφk = b'.2.push _ (hk b'.1) :=
    (StartFrame.eq_push φ.hom.frame_eq).symm
  have htr := fun χ : b.1 ⟶ b'.1 => (existsUnique_transportMap p hlift
    (existsUnique_factor_of_leftFibrations hL) o χ).choose_spec
  obtain ⟨_, _, hφa, hφe⟩ := id hφ
  have conj : ∀ {A B A' B' : CommAlgCat.{u} k} (f : A ⟶ B) (i : A' = A) (j : B = B')
      (l : A' = B') (l' : A = B), eqToHom i ≫ f ≫ eqToHom j = eqToHom l ↔ f = eqToHom l' := by
    rintro _ _ _ _ f rfl rfl rfl _
    simp
  refine ⟨⟨χ', (bijective_push_of_isMapOver hr hρ (ht b'.1) (hk b'.1)).1 ?_⟩, ?_, fun ψ hψ => ?_⟩
  · refine (b.2.push_push _ _ hχk (hk b'.1) ((keepsStart_comp_iff b.2.isConnected).2
      ⟨hχk, hk b'.1⟩)).trans (Eq.trans ?_ ((b.2.push_push _ _ (hk b.1) hφk
        ((keepsStart_comp_iff b.2.isConnected).2 ⟨hk b.1, hφk⟩)).symm.trans key))
    exact b.2.push_congr (congrArg RootedChainPoint.Hom.chain hχt)
  · refine ObjectProperty.hom_ext _ <| RootedGrassmannianPoint.Hom.ext
      ((htr χ').2 _ ⟨?_, hχt.symm⟩).symm
    have h₂ : (p.map χ).2 = eqToHom hab := congrArg Prod.snd e'
    refine hφe.trans (Prod.ext ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _))
      ?_)
    exact ((conj _ _ _ hφa hab).2 h₂).symm
  · have h₁ : ((localTransport hL o).map ψ.1).1 = φ.hom.hom := congrArg (fun f => f.hom.hom) hψ
    refine CategoryOfElements.ext _ _ _ (Subtype.ext (hu ψ.1.1 ⟨?_, ?_⟩))
    · refine ⟨b.1.2, b'.1.2, hab, Prod.ext ((fiber_map_fst p ψ.1).trans
        ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm) ?_⟩
      exact (conj _ _ _ hφa hab).1 ((congrArg Prod.snd (htr ψ.1).1.1).symm.trans
        ((congrArg (fun f => (p.map f).2) h₁).trans (congrArg Prod.snd hφe)))
    · exact (htr ψ.1).1.2.symm.trans (congrArg (t b.1 ≫ ·) h₁)

include hr in
/-- **Chains with a frame over a part that reaches the steps** are full among the points of the
Grassmannian. -/
theorem bijective_map_framedGrassmannian (b b' : (framedChains hL ρ).obj) :
    Function.Bijective ((framedGrassmannian hL hH ho).map : (b ⟶ b') → _) :=
  bijective_map_of_fibres (existsUnique_hom_of_framedGrassmannian hL hH ho hr) b b'

include hr in
/-- Chains with a frame with isomorphic images in the Grassmannian are isomorphic. -/
theorem nonempty_iso_of_framedGrassmannian {b b' : (framedChains hL ρ).obj}
    (i : (framedGrassmannian hL hH ho).obj b ≅ (framedGrassmannian hL hH ho).obj b') :
    Nonempty (b ≅ b') := by
  have h := bijective_map_framedGrassmannian hL hH ho hr
  have : (framedGrassmannian hL hH ho).toFunctor.Full := ⟨(h _ _).2⟩
  have : (framedGrassmannian hL hH ho).toFunctor.Faithful := ⟨fun {_ _} _ _ e => (h _ _).1 e⟩
  exact ⟨(framedGrassmannian hL hH ho).toFunctor.preimageIso i⟩

include hr in
/-- **Points of the Grassmannian over the locus of a part** come from chains with a frame. -/
theorem exists_hom_framedGrassmannian (hρ : IsConnectedHecke ρ)
    {a : (grassmannianGerbe k H X n).obj} (ha : a ∈ (grassmannianLabels k H X n).locus
      (Setoid.ker (labelMap o)) ((colour ρ).cluster.comap (labelMap o))) :
    ∃ (b : (framedChains hL ρ).obj) (φ : (framedGrassmannian hL hH ho).obj b ⟶ a),
      (grassmannianGerbe k H X n).p.IsHomLift (𝟙 ((grassmannianGerbe k H X n).p.obj a)) φ := by
  obtain ⟨c, m, hm⟩ :=
    exists_isMapOver_of_reachesSteps hH hr a.obj.point a.obj.operation_eq ha.1 ha.2
  let p := RootedChainPoint.toBase k H X
  have hlift := exists_isHomLift_of_leftFibrations hL
  have hfac := fun {a b c} => existsUnique_factor_of_leftFibrations hL (a := a) (b := b) (c := c)
  let t := transportHom p hlift o
  have ht := isMapOver_transportHom hlift o (p := p)
  obtain ⟨hc, -⟩ := id hm
  let c' : (localFibre hL ρ).obj := ⟨c, hc⟩
  have hk := keepsStart_of_isMapOver ho hm
  let sA : StartFrame a.obj.point.chain := ⟨(by
    have h := a.obj.operation_eq
    exact h ▸ ⟨rfl, fun _ _ => trivial⟩), a.obj.frame, a.obj.frame_proj⟩
  obtain ⟨s, hs⟩ := (bijective_push_of_isMapOver hr hρ hm hk).2 sA
  obtain ⟨χ, ⟨hχ, hχm⟩, -⟩ := IsMapOver.existsUnique_factor hfac (g := 𝟙 _) (ht c')
    (hm.congr (Category.comp_id o).symm)
  let b : (framedChains hL ρ).obj := ⟨c', s⟩
  obtain ⟨_, _, hab, e⟩ := id hχ
  have htk := keepsStart_of_isMapOver ho (ht c')
  have hχk := keepsStart_of_isMapOver (keepsStart_id rfl) hχ
  have key : (s.push _ htk).push _ hχk = sA := (s.push_push _ _ htk hχk ((keepsStart_comp_iff
    s.isConnected).2 ⟨htk, hχk⟩)).trans ((s.push_congr (congrArg RootedChainPoint.Hom.chain
      hχm)).trans hs)
  let φ : (framedGrassmannian hL hH ho).obj b ⟶ a := ObjectProperty.homMk ⟨χ,
    (congrArg Prod.fst e).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)),
    (s.push _ htk).hom_comp_of_push_eq key⟩
  have hφ : (grassmannianGerbe k H X n).p.map φ = eqToHom hab := congrArg Prod.snd e
  exact ⟨b, φ, IsHomLift.of_fac' _ _ φ hab rfl (hφ.trans ((congrArg (eqToHom hab ≫ ·)
    ((Category.id_comp _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)).symm)⟩

include hr in
/-- Points of the Grassmannian over the locus of a part are isomorphic to chains with a frame. -/
theorem exists_iso_framedGrassmannian (hρ : IsConnectedHecke ρ)
    {a : (grassmannianGerbe k H X n).obj} (ha : a ∈ (grassmannianLabels k H X n).locus
      (Setoid.ker (labelMap o)) ((colour ρ).cluster.comap (labelMap o))) :
    ∃ b : (framedChains hL ρ).obj, Nonempty (a ≅ (framedGrassmannian hL hH ho).obj b) := by
  obtain ⟨b, φ, hφ⟩ := exists_hom_framedGrassmannian hL hH ho hr hρ ha
  have := BunPicard.isIso_of_isHomLift_id (grassmannianGerbe k H X n) φ
    (R := (grassmannianGerbe k H X n).p.obj a)
  exact ⟨b, ⟨(asIso φ).symm⟩⟩

end LocalHecke

end SatakeTheory
