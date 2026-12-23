/-
Chains of filling systems that become zero in the moduli space.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.CellStabiliser
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Components
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.GluedCells
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Renumber
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.FillingStabilizer

/-!
# Chains of filling systems that become zero

A cell of filling systems of a thick surface becomes zero in the moduli space only if a mapping
class of its stabiliser does not act on it by the sign of the orientations.

The mapping class group of a union of discs keeps all filling systems. So no chain of filling
systems becomes zero in the moduli space if signs of orientations do not matter, that is, in even
degrees, or if there are no mapping classes but the identity, that is, if the discs without open
boundaries have different branes.

## Main results

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick.exists_chainRep_ne`: cells that become zero.
* `StatementNotions.OpenModuli.SurfaceFamily.IsDiscs.eq_one`: the mapping class group of discs with
  different branes.
* `StatementNotions.OpenModuli.SurfaceFamily.IsDiscs.injective_chains`: no chain of discs becomes
  zero.
-/

open CategoryTheory Manifold Set
open Function (update update_self)

universe u

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet

attribute [local instance] inhabitedExtendedSimplex

/-- Injective monotone maps are injective on the chains of the nerves. -/
theorem injective_mapChains {K : Type u} [Field K] {P P' : Type u} [PartialOrder P]
    [PartialOrder P'] {f : P → P'} (hf : Monotone f) (hi : Function.Injective f) :
    Function.Injective ((homOfSSet (nerveMap hf.functor)).mapChains K 0) := fun x y h => by
  have h' := congrArg (toLists K) h
  rw [toLists_mapChains (hf.strictMono_of_injective hi),
    toLists_mapChains (hf.strictMono_of_injective hi)] at h'
  exact toLists_injective K (Finsupp.mapDomain_injective (List.map_injective_iff.2 hi) h')

namespace SurfaceFamily

variable {L : Type u}

section Classes

variable {α β : OpenClosedBoundary L} {X Y : SurfaceFamily α β 0}

/-- A smooth isomorphism carries mapping classes along, with their action on the filling systems and
on the orientations. -/
theorem IsSmoothIso.exists_conj {φ} (h : IsSmoothIso X Y φ) (g : Y.MappingClassGroup) :
    ∃ g' : X.MappingClassGroup, (∀ A, h.fillings (g' • A) = g • h.fillings A) ∧
      (Even ((orientationTheory L).parity g') ↔ Even ((orientationTheory L).parity g)) := by
  have hT := isSmooth_orientationTheory L
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hγ : IsSmoothIso Y Y fun _ => γ.1 := γ.2
  obtain ⟨ψ, hψ, hψφ, hφψ⟩ := h.exists_symm
  have h' := (h.trans hγ).trans hψ
  obtain ⟨δ, hδ⟩ : ∃ δ : Equiv.Perm X.carrier, (fun b => ψ b ∘ γ.1 ∘ φ b) = fun _ => ⇑δ :=
    ⟨.ofBijective (ψ default ∘ γ.1 ∘ φ default) ⟨h'.injective default, h'.surjective default⟩,
      funext fun b => by
        rw [Subsingleton.elim b default]
        rfl⟩
  have hδ' : IsSmoothIso X X fun _ => δ := hδ ▸ h'
  have h1 : ∀ b x, φ b (δ x) = γ.1 (φ b x) := fun b x => by
    rw [← congrFun (congrFun hδ b) x]
    exact hφψ b _
  refine ⟨(⟨δ, hδ'⟩ : X.diffeomorphisms), fun A => Subtype.ext ?_, ?_⟩
  · refine (image_image _ _ _).trans ((image_congr fun a _ => ?_).trans (image_image _ _ _).symm)
    exact hδ'.isEmbeddingFamily.arcs_arcs h.isEmbeddingFamily h.isEmbeddingFamily
      hγ.isEmbeddingFamily h1 a
  · obtain ⟨a⟩ := hT.nonempty X
    obtain ⟨b, hb⟩ := hT.exists_carries h a
    have hb' := hT.carries_symm h hψ hψφ hb
    rw [hT.even_parity_iff _ a, hT.even_parity_iff _ b]
    constructor
    · intro h2
      have h3 := hT.carries_trans (hψ.trans hδ') h (hT.carries_trans hψ hδ' hb' h2) hb
      have e : (fun b => φ b ∘ (fun b => δ ∘ ψ b) b) = fun _ => ⇑γ.1 :=
        funext fun b => funext fun y => (h1 b _).trans (congrArg γ.1 (hφψ b y))
      exact e ▸ h3
    · intro h2
      have h3 := hT.carries_trans (h.trans hγ) hψ (hT.carries_trans h hγ hb h2) hb'
      exact hδ ▸ h3

/-- **Discs without open boundaries that have different branes** are not exchanged by any
diffeomorphism. So all diffeomorphisms are isotopic to the identity. -/
theorem IsDiscs.eq_one {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} {s : Multiset L}
    (hX : X.IsThick) (h : X.IsDiscs π s) (hs : s.Nodup) (A : X.Fillings)
    (g : X.MappingClassGroup) : g = 1 := by
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
  have hγ : IsSmoothIso X X fun _ => γ.1 := γ.2
  refine (QuotientGroup.eq_one_iff _).2 (hX.mem_isotopies A.2 fun a _ => ?_)
  obtain ⟨δ, rfl⟩ := ZerothHomotopy.mk_surjective a
  refine smul_mk_eq_self h.simplyConnectedSpace γ ?_
  rcases (X.endsAt (δ.1 0)).eq_empty_or_nonempty with h0 | h0
  · obtain ⟨n, x, hx, hx', rfl⟩ := h.exists_free
    obtain ⟨k, hk⟩ := (hx' _).1 h0
    obtain ⟨l, hl⟩ := (hx' (γ.1 (δ.1 0))).1 ((hγ.endsAt_apply default _).trans h0)
    have h1 : γ.1 (x k).1 ∈ connectedComponent (x l).1 := by
      rw [connectedComponent_eq hl, hγ.mem_connectedComponent_iff default,
        ← connectedComponent_eq hk]
      exact mem_connectedComponent
    have h2 : γ.1 (x k).1 ∈ (𝓡∂ 2).boundary X.carrier :=
      (hγ.isEmbeddingFamily.mem_boundary_iff default).2 (x k).2
    have h3 : X.label (x k) = X.label (x l) := by
      rw [← hγ.isSmoothEmbedding.label default (x k) ⟨_, h2⟩ rfl]
      refine X.isLocallyConstant_label.apply_eq_of_isPreconnected isPreconnected_connectedComponent
        mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1 ?_)
      exact mk_eq_mk_of_endsAt_eq_empty (h.simplyConnectedSpace _)
        ((hx' _).2 ⟨l, mem_connectedComponent⟩) h1
    obtain rfl : k = l := Multiset.inj_on_of_nodup_map hs k (Finset.mem_univ k) l
      (Finset.mem_univ l) h3
    rwa [← connectedComponent_eq hk]
  · exact hγ.apply_mem_of_nonempty default h0

end Classes

variable {α β : OpenBoundary L} {X : SurfaceFamily α.1 β.1 0} {K : Type u} [Field K] {d : ℤ}

/-- The chains of filling systems of a thick surface in terms of the surface of its type. -/
theorem IsThick.exists_chains_eq (hX : X.IsThick) (K : Type u) [Field K] (d : ℤ)
    (o : (orientationTheory L).Or X) :
    ∃ (t : ThickType α.1 β.1) (φ : _) (hφ : IsSmoothIso X t.surface φ)
      (o' : ∀ i : ThickType α.1 β.1, (orientationTheory L).Or i.surface), ∀ c,
        (X.allFillings o).chains (α := α) (β := β) K d c = (coverFillingFlags o').chains K d t
          ((homOfSSet (nerveMap (OrderHom.uliftMap (hφ.fillings :
            X.Fillings →o t.surface.Fillings)).monotone.functor)).mapChains K 0 c) := by
  classical
  have hT := isSmooth_orientationTheory L
  obtain ⟨ψ, hψ⟩ := ThickType.exists_isSmoothIso hX
  obtain ⟨φ, hφ, -⟩ := hψ.exists_symm
  obtain ⟨a, ha⟩ := hT.exists_carries hφ o
  refine ⟨_, φ, hφ, update (fun i => (hT.nonempty i.surface).some) _ a, fun c => ?_⟩
  rw [chains_coverFillingFlags, update_self]
  exact hφ.chains_allFillings hT ha K d c

variable [CharZero K]

/-- **A cell of filling systems of a thick surface that becomes zero in the moduli space** has a
mapping class in its stabiliser that does not act on it by the sign of the orientation. -/
theorem IsThick.exists_chainRep_ne (hX : X.IsThick) (o : (orientationTheory L).Or X)
    {A : X.Fillings} {dim : ULift.{u} X.Fillings → ℕ}
    {c : (ofSSet (nerve (ULift.{u} X.Fillings))).Chains K 0} (hc : IsCell dim ⟨A⟩ c)
    (h0 : (X.allFillings o).chains (α := α) (β := β) K d c = 0) :
    ∃ g : X.MappingClassGroup, g • A = A ∧ chainRep X.fillingsAction K g c ≠
      (((d * (orientationTheory L).parity g).negOnePow : ℤ) : K) • c := by
  obtain ⟨t, φ, hφ, o', ho'⟩ := hX.exists_chains_eq K d o
  let e := OrderHom.uliftMap.{_, _, u, u} (hφ.fillings : X.Fillings →o t.surface.Fillings)
  let F := (homOfSSet (nerveMap e.monotone.functor)).mapChains K 0
  have he : Function.Injective e := fun _ _ h =>
    ULift.ext _ _ (hφ.fillings.injective (congrArg ULift.down h))
  have hl : toLists K (F c) = Finsupp.lmapDomain K K (List.map e) (toLists K c) :=
    toLists_mapChains (e.monotone.strictMono_of_injective he) c
  obtain ⟨hc, y, -, hy⟩ := hc
  rw [hy, lmapDomain_listCone] at hl
  have := t.isThick_surface.finite_stabilizer (hφ.fillings A)
  have : Finite (MulAction.stabilizer t.surface.MappingClassGroup (e ⟨A⟩)) :=
    .of_injective (β := MulAction.stabilizer _ (hφ.fillings A))
      (fun g => ⟨g.1, congrArg ULift.down g.2⟩) fun _ _ h => Subtype.ext (congrArg (·.1) h)
  obtain ⟨g', hg', hne⟩ := (coverFillingFlags o').exists_chainRep_ne d
    ((map_ne_zero_iff F (injective_mapChains e.monotone he)).2 hc) hl ((ho' c).symm.trans h0)
  obtain ⟨g, hg, hgg'⟩ := hφ.exists_conj g'
  refine ⟨g, hφ.fillings.injective ((hg A).trans (congrArg ULift.down hg')), fun h => hne ?_⟩
  have h2 : chainRep t.surface.fillingsAction K g' (F c) = F (chainRep X.fillingsAction K g c) :=
    LinearMap.congr_fun (f := chainRep t.surface.fillingsAction K g' ∘ₗ F)
      (g := F ∘ₗ chainRep X.fillingsAction K g) (chains_ext fun B => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, chainRep_chain, Hom.mapChains_chain,
          Hom.mapChains_chain, chainRep_chain]
        exact congrArg _ (nerve.ext_of_isThin (funext fun k => congrArg ULift.up (hg _).symm))) c
  have h3 : (d * (orientationTheory L).parity g).negOnePow =
      (d * (orientationTheory L).parity g').negOnePow := by
    rw [Int.negOnePow_eq_iff, ← mul_sub]
    exact (Int.even_sub.2 hgg').mul_left d
  rw [h2, h, map_smul, h3]

/-- **Chains of filling systems of a union of discs** are determined by their images in the moduli
space. -/
theorem IsDiscs.injective_chains {π : Equiv.Perm (Fin α.1.numOpen ⊕ Fin β.1.numOpen)}
    {s : Multiset L} (hX : X.IsThick) (h : X.IsDiscs π s) (K : Type u) [Field K] [CharZero K]
    {d : ℤ} (hd : Even d ∨ s.Nodup) (o : (orientationTheory L).Or X) :
    Function.Injective ((X.allFillings o).chains (α := α) (β := β) K d) := by
  have hT := isSmooth_orientationTheory L
  obtain ⟨t, φ, hφ, o', ho'⟩ := hX.exists_chains_eq K d o
  let e := OrderHom.uliftMap.{_, _, u, u} (hφ.fillings : X.Fillings →o t.surface.Fillings)
  let F := (homOfSSet (nerveMap e.monotone.functor)).mapChains K 0
  have hF : Function.Injective F := injective_mapChains e.monotone fun _ _ h =>
    ULift.ext _ _ (hφ.fillings.injective (congrArg ULift.down h))
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  by_contra h0
  have h1 := (map_ne_zero_iff F hF).2 h0
  obtain ⟨σ, -⟩ := Finsupp.support_nonempty_iff.2 ((chainBasis K _).repr.map_ne_zero_iff.2 h1)
  let A := (σ.2.1.obj 0).down
  have := t.isThick_surface.finite_stabilizer A
  have ht : t.surface.IsDiscs (((Equiv.refl _).sumCongr (Equiv.refl _)).permCongr π) s :=
    h.renumber hφ.isSmoothEmbedding (.refl _) (.refl _) (fun b k z => by
      rcases k with k | k
      exacts [(hφ.incoming k b z).symm, (hφ.outgoing k b z).symm]) hφ.surjective
  have hA := smul_fillings_eq_self ht.simplyConnectedSpace
  obtain ⟨g, -, hg⟩ := (coverFillingFlags o').exists_chainRep_ne_of_support d
    (H := MulAction.stabilizer _ A) h1 (fun g _ _ _ => hA g A) ((ho' c).symm.trans hc)
  refine hg ?_
  have h2 : chainRep t.surface.fillingsAction K g = .id := chains_ext fun B => by
    rw [chainRep_chain]
    exact congrArg _ (nerve.ext_of_isThin (funext fun k => congrArg ULift.up (hA g _)))
  have h3 : Even (d * (orientationTheory L).parity g) := by
    rcases hd with hd | hd
    · exact hd.mul_right _
    · rw [ht.eq_one t.isThick_surface hd A g]
      exact ((hT.even_parity_iff 1 (o' t)).2
        (hT.carries_of_mem_isotopyGroup (one_mem _) _)).mul_left _
  rw [h2, Int.negOnePow_even _ h3, Units.val_one, Int.cast_one, one_smul, LinearMap.id_apply]

end SurfaceFamily

end StatementNotions.OpenModuli
