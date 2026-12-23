/-
A cup followed by the cap at the same place.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CapFlat
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Loci.CupCapComposite
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Sheaves.ZigzagPairing
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CompositeTransfer
import Canon.Lemmas.StatementNotions.KernelCalculus.CautisKamnitzer.Sheaves.CrossingInverse
import Canon.Lemmas.StatementNotions.KernelCalculus.EquivariantSheaf.ConvolutionCyclic

/-!
# A cup followed by the cap at the same place

Two chains of length `n + 2` are related by the cup at `i` and then the cap at `i` exactly when they
lie on the component of the crossing at `i` over the correspondence of the cap, and then the middle
chain is determined.  The cap being flat over the shorter chains, the two sheaves are
Tor-independent, and their two bundles live on the outer factors.  So their convolution is the
sheaf `Q` of that component, with no twist.

## Main results

* `KernelCalculus.CautisKamnitzer.capCrossRel_iff_exists_capRel`: the composed correspondence.
* `KernelCalculus.CautisKamnitzer.nonempty_twist_capCup_outer_iso`: the bundles on the composite.
* `KernelCalculus.CautisKamnitzer.nonempty_capObject_conv_cupObject`: the convolution.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
  KernelCalculus.AlgebraicGeometry.GradedRingDiagram Matrix MonoidalCategory

open scoped TensorProduct

namespace KernelCalculus.CautisKamnitzer

open _root_.CautisKamnitzer

open KernelCalculus

open Chain

variable {N n : ℕ} (hn : n + 2 ≤ N) (hn' : n ≤ N) (d : ℤ) (w : Fin 2 → ℤ)
  (i : Fin (n + 1))

include hn in
/-- **The outer pairs of a cup and the cap at the same place** are those of the component of the
crossing over the correspondence of the cap. -/
theorem capCrossRel_iff_exists_capRel {A : Type} [CommRing A] {M M' : Chain A N (n + 2)} :
    capCrossRel N (n + 2) i A M M' ↔ ∃ K : Chain A N n, CapRel i K M ∧ CapRel i K M' := by
  have hi : (i : ℕ) + 0 ≤ n := by omega
  refine Iff.trans ?_ (cupCapRel_iff_le (l := 0) hi hn).symm
  constructor
  · rintro ⟨hc, hz⟩
    refine ⟨fun k ⟨hk, h⟩ => (hc k hk (by omega)).symm, fun k hk => ?_⟩
    obtain rfl : k = i := by have := hk.1; have := hk.2; omega
    rw [← hc i (by omega) (by omega)]
    exact hz
  · rintro ⟨he, hz⟩
    refine ⟨fun k hk hki => (he k ⟨hk, by omega⟩).symm, ?_⟩
    rw [← he i ⟨by omega, Or.inl le_rfl⟩]
    exact hz i ⟨le_rfl, by omega⟩

/-- The ideal of the component over the correspondence of the cap has homogeneous components. -/
theorem hasComponents_capComponentIdeal (U : ChartSet (n + 2) × ChartSet (n + 2)) :
    HasComponents (X := crossingProduct hn d w) (capComponentIdeal hn d w i U) :=
  fun _ hx => component_mem_locusIdeal d w (Rel := capCrossRel N (n + 2) i)
    (fun _ _ _ _ f _ _ h => (capCrossRel_iff_exists_capRel hn i).2
      (((capCrossRel_iff_exists_capRel hn i).1 h).elim fun K hK =>
        ⟨K.map f, hK.1.map hn f, hK.2.map hn f⟩))
    (fun _ _ _ _ hu _ _ h => (capCrossRel_iff_exists_capRel hn i).2
      (((capCrossRel_iff_exists_capRel hn i).1 h).elim fun K hK =>
        ⟨K.scale hu, hK.1.scale hu, hK.2.scale hu⟩)) hx

/-- The ideal of the triples related by the cup and the cap at one place. -/
@[reducible] def cupCapIdeal (U : ChartSet n × ChartSet (n + 2) × ChartSet (n + 2)) :=
  compositeLocusIdeal hn hn' hn d w (fun _ _ L M => InCapCorrespondence i M L)
    (fun _ _ M L => InCapCorrespondence i M L) U

/-- Restriction keeps the ideal of the composite. -/
theorem res_mem_cupCapIdeal {U V : ChartSet n × ChartSet (n + 2) × ChartSet (n + 2)}
    (h : U ≤ V) :
    ∀ x ∈ cupCapIdeal hn hn' d w i U,
      ((chartDiagram hn' d w).prod ((chartDiagram hn d w).prod (chartDiagram hn d w))).res h x ∈
        cupCapIdeal hn hn' d w i V :=
  res_mem_compositeIdeal (X := chartDiagram hn d w) (Y := chartDiagram hn' d w)
    (Z := chartDiagram hn d w) (fun h x hx => res_mem_locusIdeal hn hn' _ h x hx)
    (fun h x hx => res_mem_locusIdeal hn' hn _ h x hx) h

/-- **The bundles of a cup and the cap at the same place on their composite** are the bundles of
`Q` pulled back from the outer factors. -/
theorem nonempty_twist_capCup_outer_iso
    (hLK : ∀ U, ∀ r ∈ capComponentIdeal hn d w i ((Map.snd (chartDiagram hn' d w)
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).base U),
      (Map.snd (chartDiagram hn' d w)
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).app U r ∈
        cupCapIdeal hn hn' d w i U) :
    Nonempty ((((chartDiagram hn' d w).prod
        ((chartDiagram hn d w).prod (chartDiagram hn d w))).twist 0).obj
      (((cupData hn' hn d w i).pullbackSpan (Map.proj₁₂ (chartDiagram hn d w) (chartDiagram hn' d w)
          (chartDiagram hn d w))).tensorSpan
        ((capData hn' hn d w i).pullbackSpan (Map.proj₂₃ (chartDiagram hn d w)
          (chartDiagram hn' d w) (chartDiagram hn d w)))).toModule ≅
      (((capComponentData hn d w i).pullbackSpan (Map.snd _ _)).restrictTo
        (cupCapIdeal hn hn' d w i) fun h x hx =>
          res_mem_cupCapIdeal hn hn' d w i h x hx).toModule) := by
  let X := chartDiagram hn d w
  let Y := chartDiagram hn' d w
  refine Subquotient.nonempty_twist_transfer_iso (X := X) (V := X)
    ((dualLineData hn d w i.succ).pullbackSpan (Map.fst X Y))
    ((lineData hn d w i.castSucc).pullbackSpan (Map.snd Y X)) (twistData hn d w i)
    (fun h x hx => res_mem_locusIdeal hn hn' _ h x hx)
    (fun h x hx => res_mem_locusIdeal hn' hn _ h x hx)
    (fun h x hx => res_mem_locusIdeal hn hn _ h x hx) 0 (fun C _ => LinearMap.id)
    (fun _ _ _ _ _ _ => rfl) (fun U v k hv j => by rw [add_zero]; exact hv j)
    (hasComponents_cupIdeal hn' hn d w i) (hasComponents_capIdeal hn' hn d w i)
    (hasComponents_capComponentIdeal hn d w i) hLK fun U => ?_
  intro C θ χ₁ χ₂ χ₃
  have e₁ : ∀ x, χ₁ ((Map.fst X Y).app (U.2.1, U.1) x) =
      χ₃ ((Map.fst X X).app U.2 x) := fun x =>
    congrArg θ (DFunLike.congr_fun (Map.proj₁₂_app_comp_fst (X := X) (Y := Y) (Z := X) U) x)
  have e₂ : ∀ x, χ₂ ((Map.snd Y X).app (U.1, U.2.2) x) =
      χ₃ ((Map.snd X X).app U.2 x) := fun x =>
    congrArg θ (DFunLike.congr_fun (Map.proj₂₃_app_comp_snd (X := X) (Y := Y) (Z := X) U) x)
  have key : ∀ {Sa : Set (Fin 2 × Fin N → chartOverlap hn U.2.1)}
      {Sb : Set (Fin 2 × Fin N → chartOverlap hn U.2.2)}
      {M : Submodule ((X.prod X).ring U.2)
        ((Fin 2 × Fin N) × Fin 2 × Fin N → (X.prod X).ring U.2)},
      (∀ x ∈ Sa, ∀ y ∈ Sb,
        (fun p => (Map.fst X X).app U.2 (x p.1) * (Map.snd X X).app U.2 (y p.2)) ∈ M) →
      ∀ a ∈ Submodule.span ((X.prod Y).ring (U.2.1, U.1))
          (((Map.fst X Y).app (U.2.1, U.1) ∘ ·) '' Sa),
        ∀ b ∈ Submodule.span ((Y.prod X).ring (U.1, U.2.2))
            (((Map.snd Y X).app (U.1, U.2.2) ∘ ·) '' Sb),
          (fun p : (Fin 2 × Fin N) × Fin 2 × Fin N => χ₁ (a p.1) * χ₂ (b p.2)) ∈
            Submodule.span C
              ((fun v : (Fin 2 × Fin N) × Fin 2 × Fin N → (X.prod X).ring U.2 =>
                χ₃ ∘ v) ''
                (M : Set ((Fin 2 × Fin N) × Fin 2 × Fin N → (X.prod X).ring U.2))) :=
    fun {Sa Sb M} hM a ha b hb =>
    Subquotient.apply₂_mem_of_mem_span Subquotient.mulVec₂
      (fun x hx y hy => by
        obtain ⟨x, hx', rfl⟩ := hx
        obtain ⟨y, hy', rfl⟩ := hy
        refine Submodule.subset_span ⟨_, hM x hx' y hy', funext fun p => ?_⟩
        exact (map_mul χ₃ _ _).trans (congrArg₂ (· * ·) (e₁ _).symm (e₂ _).symm))
      (Subquotient.comp_mem_of_mem_span χ₁ (s := ((Map.fst X Y).app (U.2.1, U.1) ∘ ·) '' Sa)
        (M := Submodule.span C ((fun v => χ₁ ∘ (Map.fst X Y).app (U.2.1, U.1) ∘ v) '' Sa))
        (fun x hx => by
          obtain ⟨x, hx, rfl⟩ := hx
          exact Submodule.subset_span ⟨x, hx, rfl⟩) ha)
      (Subquotient.comp_mem_of_mem_span χ₂ (s := ((Map.snd Y X).app (U.1, U.2.2) ∘ ·) '' Sb)
        (M := Submodule.span C ((fun v => χ₂ ∘ (Map.snd Y X).app (U.1, U.2.2) ∘ v) '' Sb))
        (fun x hx => by
          obtain ⟨x, hx, rfl⟩ := hx
          exact Submodule.subset_span ⟨x, hx, rfl⟩) hb)
  refine ⟨key (M := (twistData hn d w i).num U.2) fun x hx y hy =>
      Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩,
        _, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩,
    fun a b h => ?_, ?_⟩
  · rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact key (M := (twistData hn d w i).den U.2) (fun x hx y hy => Submodule.mem_sup_left
        (Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩,
          _, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩)) a ha b hb
    · exact key (M := (twistData hn d w i).den U.2) (fun x hx y hy => Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩,
          _, Submodule.subset_span ⟨y, hy, rfl⟩, rfl⟩)) a ha b hb
  · obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hn d w U.2.1
      (show (i : ℕ) + 1 < n + 2 by omega)
    obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hn d w U.2.2
      (show (i : ℕ) < n + 2 by omega)
    have h := isTrivialisedBy_dualLineData hn d w (k := i.succ) hb he hc
    have h' := isTrivialisedBy_lineData hn d w (k := i.castSucc) hb' he' hc'
    have hW := (h.pullback (Map.fst X X) (V := U.2)).tensor (h'.pullback (Map.snd X X) (V := U.2))
    refine ⟨_, _, _, _, _, _, _, _, _, h.pullback (Map.fst X Y) (V := (U.2.1, U.1)),
      h'.pullback (Map.snd Y X) (V := (U.1, U.2.2)), hW, ?_⟩
    refine (congrArg IsUnit ?_).mpr isUnit_one
    refine Eq.trans ?_ (map_one χ₃)
    refine Eq.trans ?_ (congrArg χ₃ hW.dot_eq_one)
    refine Eq.trans ?_ (χ₃.map_dotProduct _ _).symm
    exact congrArg₂ (· ⬝ᵥ ·) rfl (funext fun p =>
      (congrArg₂ (· * ·) (e₁ _) (e₂ _)).trans (map_mul χ₃ _ _).symm)

/-- An isomorphism up to the twist by zero is one up to no shift and no twist. -/
theorem nonempty_iso_shiftTwist_zero {P : Type} [Preorder P] {X : GradedRingDiagram P}
    {K L : DerivedCategory X.Modules} (h : Nonempty ((X.derivedTwist 0).obj K ≅ L)) :
    Nonempty (K ≅ (X.shiftTwist 0 0).obj L) :=
  h.map fun e => ((derivedTwistZeroIso X).app K).symm ≪≫ e ≪≫ ((shiftTwistZeroIso X).app L).symm

/-- **A cup followed by the cap at the same place** is the sheaf `Q` of the component of the
crossing over the correspondence of the cap. -/
theorem nonempty_capObject_conv_cupObject :
    Nonempty (kernelComp (capObject hn hn' d w i) (cupObject hn hn' d w i) ≅
      (shiftTwist _ 0 0).obj (inDegreeZero hn d w (capComponentSheaf hn d w i))) := by
  let _ := wordOrder n
  choose g hspan hg using exists_compositeCover hn hn' hn d w (isClosedRelation_cup i hn)
    (isClosedRelation_cap i hn) (Rel₃ := capCrossRel N (n + 2) i)
    (fun A _ K L s t hs ht => exists_ideal_capCross i A K L s t hs ht)
    (fun _ _ _ _ f _ _ h => CapRel.map h hn f) (fun _ _ _ _ f _ _ h => CapRel.map h hn f)
    (fun A _ M K L h h' => (capCrossRel_iff_exists_capRel hn i).2 ⟨K, h, h'⟩)
    (fun A _ M K K' L h _ k _ => h.left_unique k hn)
    (fun A _ M L v v' hM _ h => by
      obtain ⟨K, h₁, h₂⟩ := (capCrossRel_iff_exists_capRel hn i).1 h
      exact ⟨K, h₁, h₂, h₁.exists_frame_left hn hM⟩)
  refine nonempty_iso_shiftTwist_zero (nonempty_iso_of_eq ?_ ?_
    (Subquotient.nonempty_twist_convolution_iso (X := chartDiagram hn d w)
      (Y := chartDiagram hn' d w) (Z := chartDiagram hn d w) (cupData hn' hn d w i)
      (capData hn' hn d w i) (capComponentData hn d w i)
    (Subquotient.nonempty_convolution_iso_pushforward _ _ fun U => by
      obtain ⟨v, hv⟩ := U.1.2
      obtain ⟨c, e, η, hb, he, hc⟩ := exists_isStepBasis_homogeneous hn d w U.2.1
        (show (i : ℕ) + 1 < n + 2 by omega)
      obtain ⟨c', e', η', hb', he', hc'⟩ := exists_isStepBasis_homogeneous hn d w U.2.2
        (show (i : ℕ) < n + 2 by omega)
      refine ⟨_, _, _, _, ((isTrivialisedBy_dualLineData hn d w (k := i.succ) hb he hc).pullback
          (Map.fst (chartDiagram hn d w) (chartDiagram hn' d w))
            (V := (U.2.1, U.1))).isCyclicBy_restrictTo _
            (fun h x hx => res_mem_locusIdeal hn hn' _ h x hx)
            (hasComponents_cupIdeal hn' hn d w i _), _, _, _, _,
        ((isTrivialisedBy_lineData hn d w (k := i.castSucc) hb' he' hc').pullback
          (Map.snd (chartDiagram hn' d w) (chartDiagram hn d w))
            (V := (U.1, U.2.2))).isCyclicBy_restrictTo _
            (fun h x hx => res_mem_locusIdeal hn' hn _ h x hx)
            (hasComponents_capIdeal hn' hn d w i _), ?_⟩
      exact exists_resolution_exactAt_tensorRight_of_flat
        (R := chartOverlap hn U.2.1) (P := chartOverlap hn' U.1) (Q := chartOverlap hn U.2.2)
        (locusIdeal hn hn' (fun _ _ L M => InCapCorrespondence i M L) (U.2.1, U.1))
        (flat_quotient_capRel (j := (i : ℕ)) (by omega) hn (U.1.2.image (wordFrame hn'))
          (fun s hs => by
            obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hs
            exact ⟨_, rfl⟩)
          (U.2.2.2.image (wordFrame hn)) (isUniversalFor_chartChain hn' U.1)
          (isUniversalFor_chartChain hn U.2.2)
          (I := locusIdeal hn' hn (fun _ _ M L => InCapCorrespondence i M L) (U.1, U.2.2))
          fun A _ _ φ => forall_mem_locusIdeal_iff (ha := hn') (hb := hn)
            (Rel := fun _ _ M L => InCapCorrespondence i M L) (isClosedRelation_cap i hn)
            (U.1, U.2.2) φ))
    (nonempty_twist_capCup_outer_iso hn hn' d w i fun U => (hg U.2 U.1).1)
    (hasComponents_compositeIdeal (hasComponents_cupIdeal hn' hn d w i)
      (hasComponents_capIdeal hn' hn d w i))
    fun V => by
      obtain ⟨c, e, c', e', η, η', h⟩ := exists_isCrossingBasis hn d w i V
      refine ⟨_, _, _, _, h.isTrivialisedBy.isCyclicBy_restrictTo _
        (fun h x hx => res_mem_locusIdeal hn hn _ h x hx)
        (hasComponents_capComponentIdeal hn d w i V), g V, hspan V, fun s hs => ?_⟩
      rw [GradedRingDiagram.chartPos_of_nonempty hs]
      exact hg V ⟨s, hs⟩))
  · refine congr rfl ((kernelComp_eq _ _).trans
      (congr (congrArg (fun G => Functor.obj G) (congr rfl ((capObject_eq hn hn' d w i).trans ?_)))
        ((cupObject_eq hn hn' d w i).trans ?_)))
    · exact congr rfl rfl
    · exact congr rfl rfl
  · exact (inDegreeZero_eq hn d w _).trans (congr rfl rfl)

end KernelCalculus.CautisKamnitzer

end
