/-
Lemmas only: the groups of coherent systems and a rule that carries the systems between diagrams.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.DiagramSystems
import Canon.Lemmas.FurtherTheory.SuturedGraded.Proofs.LinkedDiagram
import Canon.Lemmas.StatementNotions.SuturedFloer.Cancellation
import Canon.Lemmas.Sutured.Orientations.Equivalent
import Canon.Sutured.Floer.Proofs.BalancedPathIndependence

/-!
# Transfer of coherent systems

Every coherent system of an admissible diagram has, for generic paths, one group for each `Spin^c`
structure.  For a single structure this follows from the groups of all generators: the other
structures take a system with known groups, which are finitely generated and cancel.  The groups of
a system of a diagram with connected surface, or with two circles in each component that has one,
are those of systems of all admissible diagrams.  So there is a rule that carries the systems of
each diagram to all others, composes, and keeps such groups.

## Main results

* `StatementNotions.SuturedFloer.exists_groups_forall`: groups that all admissible diagrams have.
* `StatementNotions.SuturedFloer.exists_isSuturedFloerHomology_of_orientations`: the groups of a
  system.
* `StatementNotions.SuturedFloer.exists_transfer`: the rule.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer Sutured FarFloer.Sutured FurtherTheory.SuturedGraded

noncomputable section

namespace StatementNotions.SuturedFloer

/-- **A rule that keeps values.**  If one value is taken on all distinguished types of a family,
there are maps between any two types of the family that depend on the value only, compose through
the distinguished types, and keep on these every value that is taken on all of them. -/
theorem exists_maps_of_value {ι V : Type*} {X : ι → Type*} [∀ i, Nonempty (X i)]
    (P : ∀ i, X i → V) (S : Set ι) {v₀ : V} (h₀ : ∀ i ∈ S, ∃ x, P i x = v₀) :
    ∃ t : ∀ i j, X i → X j,
      (∀ i j x y, P i x = P i y → t i j x = t i j y) ∧
      (∀ i, ∀ j ∈ S, ∀ k x, t j k (t i j x) = t i k x) ∧
      ∀ i x, (∀ j ∈ S, ∃ y, P j y = P i x) → ∀ j ∈ S, P j (t i j x) = P i x := by
  classical
  let c : V → V := fun v => if ∀ j ∈ S, ∃ y, P j y = v then v else v₀
  have hc : ∀ v, ∀ j ∈ S, ∃ y, P j y = c v := fun v j hj => by
    by_cases h : ∀ j ∈ S, ∃ y, P j y = v
    · simpa only [c, if_pos h] using h j hj
    · simpa only [c, if_neg h] using h₀ j hj
  have hcc : ∀ v, c (c v) = c v := fun v => if_pos (hc v)
  have ht : ∀ v, ∀ j ∈ S, P j (Classical.epsilon fun y => P j y = c v) = c v := fun v j hj =>
    Classical.epsilon_spec (hc v j hj)
  refine ⟨fun i j x => Classical.epsilon fun y => P j y = c (P i x),
    fun i j x y h => by simp only [h], fun i j hj k x => ?_, fun i x h j hj => ?_⟩
  · simp only [ht _ j hj, hcc]
  · rw [ht _ j hj]
    exact if_pos h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D D' : BalancedDiagram γ} [Nonempty D.Surface] [Nonempty D'.Surface]
  {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  {T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)}
  {or : T.Orientations} {or' : T'.Orientations}
  {A A' : ModuleCat.{0} ℤ} {B B' : γ.Spinc → ModuleCat.{0} ℤ}

/-- The groups of a system are those isomorphic to some of its groups. -/
theorem isSuturedFloerHomology_iff (h : IsSuturedFloerHomology or A B) :
    IsSuturedFloerHomology or A' B' ↔ Nonempty (A ≃+ A') ∧ ∀ s, Nonempty (B s ≃+ B' s) := by
  refine ⟨fun h' => ?_, fun ⟨⟨a⟩, b⟩ => ⟨h.1, h.2.mono fun J hJ =>
    ⟨⟨hJ.1.some.trans a⟩, fun s => ⟨(hJ.2 s).some.trans (b s).some⟩⟩⟩⟩
  obtain ⟨J, ⟨⟨a⟩, b⟩, ⟨a'⟩, b'⟩ := h.2.exists_and h'.2
  exact ⟨⟨a.symm.trans a'⟩, fun s => ⟨(b s).some.symm.trans (b' s).some⟩⟩

/-- Equivalent systems have the same groups. -/
theorem isSuturedFloerHomology_iff_of_areEquivalentOrientations {or or' : T.Orientations}
    (h : T.AreEquivalentOrientations or or') :
    IsSuturedFloerHomology or A B ↔ IsSuturedFloerHomology or' A B :=
  and_congr_right fun _ =>
    ⟨fun hg => hg.mono fun J hJ => ⟨⟨(h.nonempty_homology_equiv J _).some.symm.trans hJ.1.some⟩,
      fun s => ⟨(h.nonempty_homology_equiv J _).some.symm.trans (hJ.2 s).some⟩⟩,
    fun hg => hg.mono fun J hJ => ⟨⟨(h.nonempty_homology_equiv J _).some.trans hJ.1.some⟩,
      fun s => ⟨(h.nonempty_homology_equiv J _).some.trans (hJ.2 s).some⟩⟩⟩

/-- The groups of a system of a diagram with connected surface, or with two circles in each
component that has one, are groups of systems on all admissible diagrams and data. -/
theorem exists_groups_everywhere (hγ : γ.IsBalanced) (hD : D.IsAdmissible)
    (hlink : ConnectedSpace D.Surface ∨
      ∀ i, ∃ j, j ≠ i ∧ D.lower j 1 ∈ connectedComponent (D.lower i 1)) (or : T.Orientations) :
    ∃ (A : ModuleCat.{0} ℤ) (B : γ.Spinc → ModuleCat.{0} ℤ), IsSuturedFloerHomology or A B ∧
      ∀ (D' : BalancedDiagram γ) [Nonempty D'.Surface], D'.IsAdmissible →
        ∀ T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper),
          ∃ or' : T'.Orientations, IsSuturedFloerHomology or' A B := by
  obtain ⟨H, hH, hgen⟩ := exists_groups_of_orientations hγ hD
    (exists_linkedCappings (hlink.imp_right Or.inl)) T or
  exact ⟨_, H, isSuturedFloerHomology_directSum hD hgen, fun D' _ hD' T' =>
    exists_isSuturedFloerHomology hγ hD hH hD' T'⟩

/-- One pair of groups is that of systems on all admissible diagrams and data. -/
theorem exists_groups_forall (hγ : γ.IsBalanced) :
    ∃ (A : ModuleCat.{0} ℤ) (B : γ.Spinc → ModuleCat.{0} ℤ),
      ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
        ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper),
          ∃ or : T.Orientations, IsSuturedFloerHomology or A B := by
  obtain ⟨D₀, h₀, -⟩ := hγ.exists_admissibleDiagram
  obtain ⟨E, hE, hpair⟩ := exists_linkedDiagram h₀
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨ModuleCat.of ℤ ℤ, fun _ => ModuleCat.of ℤ ℤ, fun D _ =>
      hM.elim (D.inclusion (Classical.arbitrary _))⟩
  have := E.nonempty_surface hγ
  obtain ⟨T⟩ := E.nonempty_surfaceFloerData
  obtain ⟨or⟩ := T.nonempty_orientations
  obtain ⟨A, B, -, h⟩ := exists_groups_everywhere hγ hE (Or.inr hpair) or
  exact ⟨A, B, h⟩

/-- **Transfer of systems.**  There is a rule that carries coherent systems from each diagram to all
others.  It composes through admissible diagrams and sends equivalent systems to equivalent ones.
It keeps the groups if the surface of the first diagram is connected, or each of its circles shares
its component with another. -/
theorem exists_transfer (hγ : γ.IsBalanced) :
    ∃ transfer : ∀ {D D' : BalancedDiagram γ} [Nonempty D.Surface] [Nonempty D'.Surface]
          (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
          (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)),
          T.Orientations → T'.Orientations,
      (∀ {D D' D'' : BalancedDiagram γ} [Nonempty D.Surface] [Nonempty D'.Surface]
          [Nonempty D''.Surface] (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
          (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
          (T'' : SurfaceFloerData (range ∘ D''.lower) (range ∘ D''.upper)) (or : T.Orientations),
          D'.IsAdmissible → transfer T' T'' (transfer T T' or) = transfer T T'' or) ∧
      (∀ {D D' : BalancedDiagram γ} [Nonempty D.Surface] [Nonempty D'.Surface]
          (T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper))
          (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or or' : T.Orientations),
          T.AreEquivalentOrientations or or' →
            T'.AreEquivalentOrientations (transfer T T' or) (transfer T T' or')) ∧
      ∀ (D₀ : BalancedDiagram γ) [Nonempty D₀.Surface], D₀.IsAdmissible →
        (ConnectedSpace D₀.Surface ∨
          ∀ i, ∃ j, j ≠ i ∧ D₀.lower j 1 ∈ connectedComponent (D₀.lower i 1)) →
        ∀ (T₀ : SurfaceFloerData (range ∘ D₀.lower) (range ∘ D₀.upper))
          (or₀ : T₀.Orientations),
        ∃ (A : ModuleCat ℤ) (B : γ.Spinc → ModuleCat ℤ), IsSuturedFloerHomology or₀ A B ∧
          ∀ (D : BalancedDiagram γ) [Nonempty D.Surface], D.IsAdmissible →
            ∀ T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper),
              IsSuturedFloerHomology (transfer T₀ T or₀) A B := by
  let ι := Σ D : {D : BalancedDiagram γ // Nonempty D.Surface},
    have := D.2
    SurfaceFloerData (range ∘ D.1.lower) (range ∘ D.1.upper)
  let X : ι → Type := fun i =>
    have := i.1.2
    i.2.Orientations
  have : ∀ i, Nonempty (X i) := fun i =>
    have := i.1.2
    i.2.nonempty_orientations
  let P : ∀ i, X i → Set (ModuleCat.{0} ℤ × (γ.Spinc → ModuleCat.{0} ℤ)) := fun i or =>
    have := i.1.2
    {G | IsSuturedFloerHomology (D := i.1.1) (T := i.2) or G.1 G.2}
  have hP : ∀ (i : ι) (x : X i) (A : ModuleCat.{0} ℤ) (B : γ.Spinc → ModuleCat.{0} ℤ),
      (A, B) ∈ P i x → P i x = {G | Nonempty (A ≃+ G.1) ∧ ∀ s, Nonempty (B s ≃+ G.2 s)} :=
    fun i x A B h =>
      have := i.1.2
      Set.ext fun G => isSuturedFloerHomology_iff (T := i.2) h
  obtain ⟨A₀, B₀, h₀⟩ := exists_groups_forall hγ
  obtain ⟨t, hval, hcomp, hkeep⟩ := exists_maps_of_value P {i | i.1.1.IsAdmissible}
    (v₀ := {G | Nonempty (A₀ ≃+ G.1) ∧ ∀ s, Nonempty (B₀ s ≃+ G.2 s)}) fun i hi =>
      have := i.1.2
      let ⟨or, hor⟩ := h₀ i.1.1 hi i.2
      ⟨or, hP i or A₀ B₀ hor⟩
  refine ⟨fun {D D'} _ _ T T' or => t ⟨⟨D, ‹_›⟩, T⟩ ⟨⟨D', ‹_›⟩, T'⟩ or,
    fun {D D' D''} _ _ _ T T' T'' or h =>
      hcomp ⟨⟨D, ‹_›⟩, T⟩ ⟨⟨D', ‹_›⟩, T'⟩ h ⟨⟨D'', ‹_›⟩, T''⟩ or,
    fun {D D'} _ _ T T' or or' h => ?_, fun D₀ _ hD₀ hlink T₀ or₀ => ?_⟩
  · have he : t ⟨⟨D, ‹_›⟩, T⟩ ⟨⟨D', ‹_›⟩, T'⟩ or = t ⟨⟨D, ‹_›⟩, T⟩ ⟨⟨D', ‹_›⟩, T'⟩ or' := by
      exact hval _ _ _ _ (Set.ext fun G =>
        isSuturedFloerHomology_iff_of_areEquivalentOrientations h)
    simp only [he]
    exact fun _ _ _ _ _ _ _ _ => rfl
  · obtain ⟨A, B, h, hall⟩ := exists_groups_everywhere hγ hD₀ hlink or₀
    refine ⟨A, B, h, fun D _ hD T => ?_⟩
    have hk := hkeep ⟨⟨D₀, ‹_›⟩, T₀⟩ or₀ (fun i hi => ?_) ⟨⟨D, ‹_›⟩, T⟩ hD
    · exact (Set.ext_iff.1 hk (A, B)).2 h
    · have := i.1.2
      obtain ⟨or, hor⟩ := hall i.1.1 hi i.2
      exact ⟨or, (hP i or A B hor).trans (hP ⟨⟨D₀, ‹_›⟩, T₀⟩ or₀ A B h).symm⟩

/-- The homology of any set of generators is finitely generated. -/
theorem fg_homology (J : T.Path) (or : T.Orientations) (G : Set D.Generator) :
    AddGroup.FG (T.homology J or G) := by
  have := finite_generator (D := D)
  have : Module.Finite ℤ (T.homology J or G) := by
    unfold SurfaceFloerData.homology CoherentOrientation.signedHomology
    infer_instance
  exact Module.Finite.iff_addGroup_fg.1 this

/-- **The group of one structure** of any system does not depend on the generic path. -/
theorem exists_spincHomology_group (hγ : γ.IsBalanced) (hD : D.IsAdmissible) (or : T.Orientations)
    (s : γ.Spinc) : ∃ H : ModuleCat.{0} ℤ,
      T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s ≃+ H) := by
  classical
  obtain ⟨A₀, B₀, h₀⟩ := exists_groups_forall hγ
  obtain ⟨or₀, -, hor₀⟩ := h₀ D hD T
  obtain ⟨m, hm⟩ := exists_spincHomology_eq fun t => if t = s then or else or₀
  obtain ⟨G, _, hG⟩ := hasPathIndependence_balanced γ D hD T m
  let C : Type := ⨁ t : {t // t ≠ s}, B₀ t
  have hmem : ∀ x t, D.IsGeneratorSpinc x t → (D.IsGeneratorSpinc x s ↔ t = s) := fun x t ht =>
    ⟨fun h => (D.existsUnique_isGeneratorSpinc x).unique ht h, fun h => h ▸ ht⟩
  have hother : ∀ J, (∀ t, Nonempty (T.spincHomology J or₀ t ≃+ B₀ t)) →
      Nonempty (T.homology J m {x | D.IsGeneratorSpinc x s}ᶜ ≃+ C) := fun J hJ => by
    obtain ⟨e⟩ := nonempty_homology_equiv_directSum_spincHomology J m {x | D.IsGeneratorSpinc x s}ᶜ
      (· ≠ s) fun x t ht => not_congr (hmem x t ht)
    have he : ∀ t : {t // t ≠ s}, Nonempty (T.spincHomology J m t ≃+ B₀ t) := fun t => by
      rw [hm, if_neg t.2]
      exact hJ t
    exact ⟨e.trans (DFinsupp.mapRange.addEquiv fun t => (he t).some)⟩
  have key : T.HoldsForGenericPath fun J => Nonempty (T.spincHomology J or s × C ≃+ G) :=
    (hG.and hor₀).mono fun J ⟨⟨g⟩, _, hJ⟩ => by
      obtain ⟨e⟩ := nonempty_homology_univ_equiv_prod J m {x | D.IsGeneratorSpinc x s} (· = s) hmem
      obtain ⟨c⟩ := hother J hJ
      have hs : T.spincHomology J or s = T.homology J m {x | D.IsGeneratorSpinc x s} :=
        ((hm J s).trans (by rw [if_pos rfl])).symm
      rw [hs]
      exact ⟨((AddEquiv.refl _).prodCongr c.symm).trans (e.symm.trans g)⟩
  obtain ⟨J₁, ⟨g₁⟩, -, hJ₁⟩ := key.exists_and hor₀
  obtain ⟨c⟩ := hother J₁ hJ₁
  have := fg_homology J₁ m {x | D.IsGeneratorSpinc x s}ᶜ
  have : AddGroup.FG C := AddGroup.fg_of_surjective (f := c.toAddMonoidHom) c.surjective
  exact ⟨T.spincHomology J₁ or s, key.mono fun J ⟨g⟩ => nonempty_addEquiv_of_prod (g.trans g₁.symm)⟩

/-- **Every system has groups** for generic paths. -/
theorem exists_isSuturedFloerHomology_of_orientations (hγ : γ.IsBalanced) (hD : D.IsAdmissible)
    (or : T.Orientations) : ∃ (A : ModuleCat.{0} ℤ) (B : γ.Spinc → ModuleCat.{0} ℤ),
      IsSuturedFloerHomology or A B := by
  choose H hH using exists_spincHomology_group hγ hD or
  exact ⟨_, H, isSuturedFloerHomology_directSum hD hH⟩

end StatementNotions.SuturedFloer

end
