/-
Cabling functors of tubes with reflected discs.
-/
import Canon.Lemmas.FoamCategories.Kirby.CablingRelations.Presentations2.Transport
import Canon.Lemmas.Knot.Cobordism.SpaceMotion
import Canon.Lemmas.Knot.SphereBridge
import Canon.Lemmas.Knot.TubeDiscFamily
import Canon.Lemmas.Lasagna.PlaceTurns
import Canon.Lemmas.FurtherNotions.CableSpaces
import Canon.Models.FurtherNotions.ColouredUnique.FixedNeighbourhood
import Canon.Models.FurtherNotions.ColouredUnique.ShellTransport

/-!
# Cabling functors and reflections of the discs

Reflecting the discs of some components of a tube changes neither the parallels nor the strip
pictures; on those components it negates the fields of the framed cables.  Half turns round the
parallels, supported in small tubes about them, carry the one framed cable to the other, and the
shells over a cobordism to shells over its image, from which a motion of the slab leads back to
the cobordism.  So a cabling functor of a tube is one of the reflected tube.

## Main results

* `FoamCat.KirbyColour.IsCablingFunctor.of_reflection`: the cabling functor of the reflected
  tube.
-/

noncomputable section

open CategoryTheory
open scoped Manifold ContDiff DirectSum Topology ComplexConjugate
open Lasagna (copyRadius)
open Set Filter

namespace FoamCat.KirbyColour

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere `S³`. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {L : Knot.Link (𝓡 3) E3 n} {T T₀ : Knot.Tube L} {ε : Fin n → Bool}

section Reflected

variable (hT₀ : ∀ i (t : ℝ) (w : ℂ), T₀ i (t, w) = T i (t, if ε i then w else conj w))
include hT₀

/-- The reflection fixes the real points of the discs. -/
theorem reflection_apply_ofReal (i : Fin n) (t r : ℝ) : T₀ i (t, (r : ℂ)) = T i (t, (r : ℂ)) := by
  rw [hT₀]
  cases ε i <;> simp

/-- The cables of the reflected tube have the parallels of those of the tube. -/
theorem alternatingCable_reflection (m : Fin n → ℕ) :
    alternatingCable T₀ m = alternatingCable T m :=
  Knot.Link.ext fun _ _ => reflection_apply_ofReal hT₀ _ _ _

/-- The strip pictures of the reflected tube are those of the tube. -/
theorem pictureParts_reflection {m : Fin n → ℕ} (i : Fin n) (γ : Parallel m → ℝ → ℝ)
    (c : ℝ → ℝ × ℝ) : strandPart T₀ γ ∪ arcPart T₀ i c = strandPart T γ ∪ arcPart T i c := by
  simp only [strandPart, arcPart, reflection_apply_ofReal hT₀]

variable {m : Fin n → ℕ} {i : Fin n} {j : ℕ}

/-- An annulus born between parallels is one of the reflected tube. -/
theorem IsPairBirth.of_reflection
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T (addPair m i))}
    (hS : IsPairBirth T m i j S)
    {S' : Knot.LinkCobordism (alternatingCable T₀ m) (alternatingCable T₀ (addPair m i))}
    (e : S'.carrier = S.carrier) : IsPairBirth T₀ m i j S' := by
  obtain ⟨hj, γ, c, hp, hc⟩ := hS
  exact ⟨hj, γ, c, hp, by rw [e, hc, pictureParts_reflection hT₀]⟩

/-- An annulus dying between parallels is one of the reflected tube. -/
theorem IsPairDeath.of_reflection
    {S : Knot.LinkCobordism (alternatingCable T (addPair m i)) (alternatingCable T m)}
    (hS : IsPairDeath T m i j S)
    {S' : Knot.LinkCobordism (alternatingCable T₀ (addPair m i)) (alternatingCable T₀ m)}
    (e : S'.carrier = S.carrier) : IsPairDeath T₀ m i j S' := by
  obtain ⟨hj, γ, c, hp, hc⟩ := hS
  exact ⟨hj, γ, c, hp, by rw [e, hc, pictureParts_reflection hT₀]⟩

/-- A cylinder with a handle on a parallel is one of the reflected tube. -/
theorem IsHandledCylinder.of_reflection {a : Parallel m}
    {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m)}
    (hS : IsHandledCylinder T m a S)
    {S' : Knot.LinkCobordism (alternatingCable T₀ m) (alternatingCable T₀ m)}
    (e : S'.carrier = S.carrier) : IsHandledCylinder T₀ m a S' := by
  have hpar : parallelCurve T₀ a = parallelCurve T a :=
    funext fun t => reflection_apply_ofReal hT₀ _ _ _
  have hflat : {q : E3 × ℝ | q.1 ∈ (alternatingCable T₀ m).carrier} =
      {q : E3 × ℝ | q.1 ∈ (alternatingCable T m).carrier} := by
    rw [alternatingCable_reflection hT₀]
  obtain ⟨φ, hcyl, hdisc, hrange, hout, hin⟩ := hS
  refine ⟨φ, ?_⟩
  dsimp only
  rw [e, hpar, hflat]
  exact ⟨hcyl, hdisc, hrange, hout, hin⟩

omit hT₀ in
/-- **Half turns round the parallels.**  For each number `N` there are an isotopy of space that
fixes every parallel and the extension of its end to the sphere which negates the fields of the
first `N` parallels on the reflected components; on a cable with at most `N` parallels of each
component the extensions for larger numbers act on the homology in the same way. -/
theorem exists_halfTurns {k : Type} [CommRing k] {N₀ : ℕ} (A : Lasagna.Theory.{0} k N₀)
    (hT₀ : ∀ i (t : ℝ) (w : ℂ), T₀ i (t, w) = T i (t, if ε i then w else conj w)) :
    ∃ (Θ : ℕ → ℝ → E3 → E3) (h : ℕ → E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3)
      (Ξ : ℕ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (hi : ∀ N, Manifold.IsSmoothlyIsotopicRefl (Ξ N))
      (hK : ∀ N m, (∀ i, m i ≤ N) → (framedCable T m).IsMappedTo (Ξ N) (framedCable T₀ m)),
      (∀ N, Manifold.IsSupportedFamily univ (Θ N)) ∧ (∀ N x, h N x = Θ N 1 x) ∧
      (∀ N x, Ξ N (Knot.stereoInv x) = Knot.stereoInv (h N x)) ∧
      (∀ N s m a t, Θ N s (alternatingCable T m a t) = alternatingCable T m a t) ∧
      ∀ N N' m (hm : ∀ i, m i ≤ N) (hm' : ∀ i, m i ≤ N'), N ≤ N' → ∀ p x,
        A.transport (Ξ N') (Lasagna.preserves_of_isotopicRefl (hi N')) _ _ (hK N' m hm') p x =
          A.transport (Ξ N) (Lasagna.preserves_of_isotopicRefl (hi N)) _ _ (hK N m hm) p x := by
  classical
  obtain ⟨ρ, hρ⟩ := Lasagna.exists_placeTurns
  let σ : ℕ → Fin n → ℝ → ℂ → ℂ := fun N i => if ε i then fun _ w => w else ρ N
  have hσ : ∀ N i, Manifold.IsSupportedFamily (Metric.ball (0 : ℂ) 1) (σ N i) := fun N i => by
    simp only [σ]
    split
    · exact .refl _
    · exact (hρ N).1
  choose Θ hΘ hΘT using fun N => T.exists_supportedFamily_of_discFamily (hσ N)
  choose h Ξ₀ hh _ _ using fun N => (hΘ N).exists_sphereEnd
  choose Ψ hΨ hΨ0 hΨpole hΨΘ using fun N => (hΘ N).exists_sphereFamily
  have hi : ∀ N, Manifold.IsSmoothlyIsotopicRefl (Ψ N 1) := fun N =>
    .of_family (Ψ := Ψ N) (hΨ N) (hΨ0 N) fun _ => rfl
  have hΞh : ∀ N x, Ψ N 1 (Knot.stereoInv x) = Knot.stereoInv (h N x) := fun N x => by
    rw [hΨΘ, hh]
  have hfix : ∀ N s m a t, Θ N s (alternatingCable T m a t) = alternatingCable T m a t := by
    intro N s m a t
    refine (hΘT N s _ _ _).trans (congrArg (fun w : ℂ => T _ (_, w)) ?_)
    simp only [σ]
    split
    · rfl
    · exact (hρ N).2.1 _ _
  have hK : ∀ N m, (∀ i, m i ≤ N) →
      (framedCable T m).IsMappedTo (Ψ N 1) (framedCable T₀ m) := by
    intro N m hm
    refine FurtherNotions.KirbyColour.isMappedTo_framedCable_of_turn hT₀ (hΞh N)
      (σ := fun i => σ N i 1) (fun i t w => by rw [hh, hΘT]) m fun i j hj => ?_
    simp only [σ]
    split
    · rfl
    · exact ((hρ N).2.2 j (hj.trans_le (hm i))).1
  refine ⟨Θ, h, fun N => Ψ N 1, hi, hK, hΘ, hh, hΞh, hfix, fun N N' m hm hm' hNN p x => ?_⟩
  -- the difference of two half turns rests beside the cable
  obtain ⟨Θ', hΘ', hinv⟩ := (hΘ N).exists_inverse
  obtain ⟨R, hR, hR0, hRpole, hRΘ⟩ := (hΘ'.comp (hΘ N')).exists_sphereFamily
  have hcomp : (R 1).trans (Ψ N 1) = Ψ N' 1 := by
    refine Diffeomorph.ext fun y => ?_
    show Ψ N 1 (R 1 y) = Ψ N' 1 y
    by_cases hy : y = Knot.spherePole
    · rw [hy, hRpole, hΨpole, hΨpole]
    · obtain ⟨z, rfl⟩ : y ∈ range Knot.stereoInv := by
        rw [Knot.range_stereoInv_eq_compl_pole]
        exact hy
      rw [hRΘ, hΨΘ, hΨΘ, (hinv 1 _).2]
  set V : Set E3 := interior {z | ∀ s, Θ' s (Θ N' s z) = z}
  have hV : ∀ a t, alternatingCable T m a t ∈ V := by
    intro a t
    set b := (Fintype.equivFin (Parallel m)).symm a
    have hj : (b.2 : ℕ) < N := b.2.2.trans_le (hm b.1)
    obtain ⟨W, hW, hWo, hrW⟩ : ∃ W : Set ℂ, (∀ w ∈ W, ∀ s, σ N' b.1 s w = σ N b.1 s w) ∧
        IsOpen W ∧ (copyRadius b.2 : ℂ) ∈ W := by
      refine eventually_nhds_iff.1 ?_
      simp only [σ]
      split
      · exact Eventually.of_forall fun _ _ => rfl
      · exact ((hρ N).2.2 _ hj).2 N' hNN
    refine interior_maximal ?_ (T.isOpenMap b.1 _ (isOpen_univ.prod hWo)) ⟨_, ⟨mem_univ _, hrW⟩, rfl⟩
    rintro _ ⟨⟨u, w⟩, hw, rfl⟩ s
    show Θ' s (Θ N' s (T b.1 (u, w))) = T b.1 (u, w)
    rw [hΘT, hW w hw.2 s, ← hΘT N s, (hinv s _).1]
  set U : Set S3 := Knot.stereoInv '' V
  have hUo : IsOpen U :=
    (Topology.IsOpenEmbedding.mk Knot.isEmbedding_stereoInv (by
      rw [Knot.range_stereoInv_eq_compl_pole]
      exact isOpen_compl_singleton)).isOpenMap _ isOpen_interior
  have hUfix : ∀ s, ∀ q ∈ U, R s q = q := by
    rintro s _ ⟨z, hz, rfl⟩
    have hz' : ∀ s, Θ' s (Θ N' s z) = z := interior_subset hz
    rw [hRΘ, hz' s]
  have hKU : (framedCable T m).carrier ⊆ U := by
    rintro _ ⟨_, ⟨a, t, -, -, rfl⟩, rfl⟩
    exact ⟨_, hV a t, rfl⟩
  have hdR : ∀ v : TangentBundle (𝓡 3) S3, v.proj ∈ U → tangentMap (𝓡 3) (𝓡 3) (R 1) v = v := by
    intro v hv
    have he : (R 1 : S3 → S3) =ᶠ[𝓝 v.proj] id :=
      eventually_of_mem (hUo.mem_nhds hv) fun q hq => hUfix 1 q hq
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) (R 1) v.proj v.2 = v.2
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  have hKR : (framedCable T m).IsMappedTo (R 1) (framedCable T m) :=
    ⟨(image_congr fun v hv => hdR v (hKU (mem_image_of_mem _ hv))).trans (image_id' _),
      (image_congr fun v hv => hdR v (by
        obtain ⟨a, t, rfl⟩ := hv
        exact ⟨_, hV a t, rfl⟩)).trans (image_id' _)⟩
  have hiR : Manifold.IsSmoothlyIsotopicRefl (R 1) := .of_family (Ψ := R) hR hR0 fun _ => rfl
  have hcomp' : (framedCable T m).IsMappedTo ((R 1).trans (Ψ N 1)) (framedCable T₀ m) := by
    rw [hcomp]
    exact hK N' m hm'
  have key := A.transport_trans' (R 1) (Ψ N 1) (Lasagna.preserves_of_isotopicRefl hiR)
    (Lasagna.preserves_of_isotopicRefl (hi N))
    (by rw [hcomp]; exact Lasagna.preserves_of_isotopicRefl (hi N'))
    (framedCable T m) (framedCable T m) (framedCable T₀ m) hKR (hK N m hm) hcomp' p x
  rw [A.transport_eq_self_of_family hR hR0 hUo hKU hUfix] at key
  rw [← key]
  congr 2
  exact hcomp.symm

variable {k : Type} [Field k] [CharZero k]

/-- **A cabling functor of a tube is one of the reflected tube**: the discs of any components may
be reflected. -/
theorem IsCablingFunctor.of_reflection {A : Lasagna.Theory.{0} k 2} {Φ : MultilinearFunctor k n}
    {d : (Fin n → ZMod 2) → ℤ × ℤ} (hΦ : IsCablingFunctor A T Φ d) :
    IsCablingFunctor A T₀ Φ d := by
  obtain ⟨Θ, h, Ξ, hi, hK, hΘ, hh, hΞh, hfix, hτ⟩ := exists_halfTurns A hT₀
  obtain ⟨η, hcup, hcap, hdot⟩ := hΦ.exists_cableIso
  let N : (Fin n → ℕ) → ℕ := fun m => Finset.univ.sup m
  have hN : ∀ m i, m i ≤ N m := fun m i => Finset.le_sup (Finset.mem_univ i)
  have hNpair : ∀ m i, N m ≤ N (addPair m i) := fun m i =>
    Finset.sup_mono_fun fun l _ => Nat.le_add_right _ _
  let τ : ∀ (M : ℕ) (m : Fin n → ℕ), (∀ i, m i ≤ M) → ∀ p,
      A.space (framedCable T m) p ≃ₗ[k] A.space (framedCable T₀ m) p := fun M m hm =>
    A.transport (Ξ M) (Lasagna.preserves_of_isotopicRefl (hi M)) _ _ (hK M m hm)
  -- a shell of the reflected tube over the same surface
  have step : ∀ {m m' : Fin n → ℕ} (M : ℕ) (hm : ∀ i, m i ≤ M) (hm' : ∀ i, m' i ≤ M)
      {S : Knot.LinkCobordism (alternatingCable T m) (alternatingCable T m')}
      {E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m')},
      E.IsShellOver S → ∃ (S' : Knot.LinkCobordism (alternatingCable T₀ m) (alternatingCable T₀ m'))
        (E' : Lasagna.Diagram (fun _ : Unit => framedCable T₀ m) (framedCable T₀ m')),
        S'.carrier = S.carrier ∧ E'.IsShellOver S' ∧ ∀ {p q : ℤ × ℤ} {x : A.space (framedCable T m) p}
          {y : A.space (framedCable T m') q}, IsShellImage E x y →
            IsShellImage E' (τ M m hm p x) (τ M m' hm' q y) := by
    intro m m' M hm hm' S E hE
    have happ : ∀ (m : Fin n → ℕ) a t,
        alternatingCable T₀ m a t = h M (alternatingCable T m a t) := fun m a t => by
      rw [alternatingCable_reflection hT₀, hh, hfix]
    obtain ⟨S₁, hS₁⟩ := S.exists_spaceMap (h M) (happ m) (happ m')
    obtain ⟨E₁, hE₁, hev⟩ := hE.exists_carried (hi M) (hΞh M) (hK M m hm) (hK M m' hm') hS₁
    obtain ⟨S₂, hS₂⟩ := S.exists_spaceMap (Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞)
      (L₀' := alternatingCable T₀ m) (L₁' := alternatingCable T₀ m')
      (fun a t => reflection_apply_ofReal hT₀ _ _ _)
      (fun a t => reflection_apply_ofReal hT₀ _ _ _)
    have hS₂' : S₂.carrier = S.carrier := hS₂.trans (image_id' S.carrier)
    obtain ⟨ψ, hψ, hψ0, hψfix, himg⟩ :=
      S.exists_slabFamily_undo (hΘ M) (fun s => hfix M s m) (fun s => hfix M s m') (hh M)
    obtain ⟨E₂, hE₂, htot⟩ := A.exists_isShellOver_of_slabFamily hE₁ ψ hψ hψ0 hψfix
      (S' := S₂) (by rw [hS₁, hS₂', himg])
    refine ⟨S₂, E₂, hS₂', hE₂, fun {p q x y} hx => ?_⟩
    have h1 : IsShellImage E₁ (τ M m hm p x) (τ M m' hm' q y) :=
      isShellImage_transport (τ := τ M m hm) (τ' := τ M m' hm') (hev A) hx
    exact (A.totalMap_of E₂ p _).symm.trans
      ((LinearMap.congr_fun htot _).trans ((A.totalMap_of E₁ p _).trans h1))
  refine ⟨⟨fun t m p => (η t m p).trans (τ (N m) m (hN m) _), ?_, ?_, ?_⟩⟩
  · intro t m i j hj
    obtain ⟨S, E, hS, hE, hη⟩ := hcup t m i j hj
    have hm : ∀ l, m l ≤ N (addPair m i) := fun l => (hN m l).trans (hNpair m i)
    obtain ⟨S', E', hS', hE', himg⟩ := step _ hm (hN _) hE
    refine ⟨S', E', hS.of_reflection hT₀ hS', hE', fun p x => ?_⟩
    have h1 := himg (hη p x)
    simp only [τ, hτ _ _ m (hN m) hm (hNpair m i)] at h1
    exact h1
  · intro t m i j hj
    obtain ⟨S, E, hS, hE, hη⟩ := hcap t m i j hj
    have hm : ∀ l, m l ≤ N (addPair m i) := fun l => (hN m l).trans (hNpair m i)
    obtain ⟨S', E', hS', hE', himg⟩ := step _ (hN _) hm hE
    refine ⟨S', E', hS.of_reflection hT₀ hS', hE', fun p x => ?_⟩
    have h1 := himg (hη p x)
    simp only [τ, hτ _ _ m (hN m) hm (hNpair m i)] at h1
    exact h1
  · intro t m a
    obtain ⟨S, E, hS, hE, hη⟩ := hdot t m a
    obtain ⟨S', E', hS', hE', himg⟩ := step _ (hN m) (hN m) hE
    refine ⟨S', E', hS.of_reflection hT₀ hS', hE', fun p x => ?_⟩
    have h1 := himg (hη p x)
    rw [map_smul] at h1
    exact h1

end Reflected

end FoamCat.KirbyColour

end
