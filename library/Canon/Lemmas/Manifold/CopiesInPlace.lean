/-
Copies of a manifold put into another manifold in place of a closed set.
-/
import Canon.Lemmas.Manifold.DiscreteCopies
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.OpenGluingDesc
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Copies of a manifold in place of a closed set

Let `K` be a closed subset of a manifold `W` and `A` a closed subset of a manifold `Q`.  Copies of
`Q` are put in place of `K` when a manifold `M` is the union of the open subset `W \ K` and of open
copies of `Q`, of which only the copies of `A` lie outside `W \ K`.  For `Q = ℂ × ℝ` and the axis
`A = 0 × ℝ` these are open handles.

## Main definitions

* `Manifold.IsInPlace I I' J K A q j h`.

## Main results

* `Manifold.IsInPlace.exists_desc`: smooth functions on `M` from functions on the pieces.
* `Manifold.exists_isInPlace`: existence, with an orientation.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

section Structure

variable {E E' F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {H H' H'' : Type} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace H''] (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H')
  (J : ModelWithCorners ℝ F H'') {W Q M : Type} [TopologicalSpace W] [ChartedSpace H W]
  [TopologicalSpace Q] [ChartedSpace H' Q] [TopologicalSpace M] [ChartedSpace H'' M] {ι : Type*}

/-- The manifold `M` is `W` with copies of `Q` in place of the closed set `K`: the map `j` is an
open embedding of `W \ K`, the maps `h i` are disjoint open embeddings of `Q`, which off `A` are
given by `q i` as parts of `W \ K`, and the copies of `A` fill the complement of the image of
`j`. -/
structure IsInPlace (K : Set W) (A : Set Q) (q : ι → Q → W) (j : W → M) (h : ι → Q → M) :
    Prop where
  /-- The set taken out is closed. -/
  isClosed : IsClosed K
  /-- The rest is mapped by a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x ∉ K, IsLocalDiffeomorphAt I J ∞ j x
  /-- The rest is mapped injectively. -/
  injOn : InjOn j Kᶜ
  /-- The copies are mapped by local diffeomorphisms. -/
  isLocalDiffeomorph : ∀ i, IsLocalDiffeomorph I' J ∞ (h i)
  /-- The copies are embedded disjointly. -/
  injective : ∀ {i k p r}, h i p = h k r → i = k ∧ p = r
  /-- Off `A` a copy consists of old points. -/
  notMem : ∀ i, ∀ p ∉ A, q i p ∉ K
  /-- Off `A` a copy is given by the attaching map. -/
  apply_eq : ∀ i, ∀ p ∉ A, h i p = j (q i p)
  /-- The copies of `A` are new. -/
  apply_ne : ∀ i, ∀ p ∈ A, ∀ x ∉ K, j x ≠ h i p
  /-- There are no other points. -/
  cover : ∀ m, (∃ x ∉ K, j x = m) ∨ ∃ i, ∃ p ∈ A, h i p = m

variable {I I' J} {K : Set W} {A : Set Q} {q : ι → Q → W} {j : W → M} {h : ι → Q → M}

/-- A map out of the manifold with the copies, from maps of the pieces that agree off `A`. -/
theorem IsInPlace.exists_desc (P : IsInPlace I I' J K A q j h) {Z : Type*} {f : W → Z}
    {g : ι → Q → Z} (hfg : ∀ i, ∀ p ∉ A, g i p = f (q i p)) :
    ∃ u : M → Z, (∀ x ∉ K, u (j x) = f x) ∧ ∀ i p, u (h i p) = g i p := by
  classical
  have hex : ∀ m, ∃ z : Z, (∀ x ∉ K, j x = m → z = f x) ∧ ∀ i, ∀ p ∈ A, h i p = m → z = g i p := by
    intro m
    rcases P.cover m with ⟨x, hx, rfl⟩ | ⟨i, p, hp, rfl⟩
    · exact ⟨f x, fun y hy e => congrArg f (P.injOn hy hx e).symm,
        fun i p hp e => absurd e.symm (P.apply_ne i p hp x hx)⟩
    · exact ⟨g i p, fun y hy e => absurd e (P.apply_ne i p hp y hy), fun k r _ e => by
        obtain ⟨rfl, rfl⟩ := P.injective e
        rfl⟩
  choose u hu hu' using hex
  refine ⟨u, fun x hx => hu _ x hx rfl, fun i p => ?_⟩
  by_cases hp : p ∈ A
  · exact hu' _ i p hp rfl
  · rw [P.apply_eq i p hp, hfg i p hp]
    exact hu _ _ (P.notMem i p hp) rfl

variable {H₀ : Type} [TopologicalSpace H₀] {J₀ : ModelWithCorners ℝ G H₀} {Z : Type}
  [TopologicalSpace Z] [ChartedSpace H₀ Z] {u : M → Z}

/-- A map of the manifold with the copies is smooth at an old point where it is smooth on `W`. -/
theorem IsInPlace.contMDiffAt_old (P : IsInPlace I I' J K A q j h) {f : W → Z}
    (hu : ∀ x ∉ K, u (j x) = f x) {x : W} (hx : x ∉ K) (hf : ContMDiffAt I J₀ ∞ f x) :
    ContMDiffAt J J₀ ∞ u (j x) :=
  (P.isLocalDiffeomorphAt x hx).contMDiffAt_comp_iff.1
    (hf.congr_of_eventuallyEq (eventually_of_mem (P.isClosed.isOpen_compl.mem_nhds hx) hu))

/-- A map of the manifold with the copies is smooth at a point of a copy where it is smooth on the
copy. -/
theorem IsInPlace.contMDiffAt_copy (P : IsInPlace I I' J K A q j h) {i : ι} {p : Q}
    (hu : ContMDiffAt I' J₀ ∞ (fun r => u (h i r)) p) : ContMDiffAt J J₀ ∞ u (h i p) :=
  (P.isLocalDiffeomorph i p).contMDiffAt_comp_iff.1 hu

/-- The manifold with the copies may be replaced by a diffeomorphic one, over another model. -/
theorem IsInPlace.comp_diffeomorph {M' : Type} [TopologicalSpace M'] [ChartedSpace H₀ M']
    (P : IsInPlace I I' J K A q j h) (Φ : M ≃ₘ^∞⟮J, J₀⟯ M') :
    IsInPlace I I' J₀ K A q (Φ ∘ j) fun i => Φ ∘ h i where
  isClosed := P.isClosed
  isLocalDiffeomorphAt x hx := (P.isLocalDiffeomorphAt x hx).comp J₀ M' (Φ.isLocalDiffeomorph _)
  injOn := Φ.injective.injOn.comp P.injOn (mapsTo_univ _ _)
  isLocalDiffeomorph i p := (P.isLocalDiffeomorph i p).comp J₀ M' (Φ.isLocalDiffeomorph _)
  injective h := P.injective (Φ.injective h)
  notMem := P.notMem
  apply_eq i p hp := congrArg Φ (P.apply_eq i p hp)
  apply_ne i p hp x hx h := P.apply_ne i p hp x hx (Φ.injective h)
  cover m := by
    rcases P.cover (Φ.symm m) with ⟨x, hx, h⟩ | ⟨i, p, hp, h⟩
    · exact Or.inl ⟨x, hx, (congrArg Φ h).trans (Φ.apply_symm_apply m)⟩
    · exact Or.inr ⟨i, p, hp, (congrArg Φ h).trans (Φ.apply_symm_apply m)⟩

end Structure

section Existence

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W Q : Type} [TopologicalSpace W] [T2Space W]
  [SecondCountableTopology W] [ChartedSpace H W] [IsManifold I ∞ W] [IsManifold I 1 W]
  [TopologicalSpace Q] [T2Space Q] [SecondCountableTopology Q] [ChartedSpace H Q]
  [IsManifold I ∞ Q] [IsManifold I 1 Q]

/-- **Copies can be put in place of a closed set**, and an orientation of `W` that each attaching
map keeps or reverses extends. -/
theorem exists_isInPlace {ι : Type} [Countable ι] {K : Set W} (hK : IsClosed K)
    (hι : IsEmpty ι → K = ∅) {A : Set Q} (hA : IsClosed A) (hA' : Aᶜ.Nonempty) {q : ι → Q → W}
    (hqK : ∀ i, ∀ p ∉ A, q i p ∉ K) (hq : ∀ i, ∀ p ∉ A, IsLocalDiffeomorphAt I I ∞ (q i) p)
    (hqi : ∀ i k, ∀ p ∉ A, ∀ r ∉ A, q i p = q k r → i = k ∧ p = r)
    (hsep : ∀ i, ∀ p ∈ A, ∀ x ∉ K, ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 p, ∀ r ∈ V, r ∉ A → q i r ∉ U)
    (o : Orientation I W) (o' : Orientation I Q)
    (ho : ∀ i, (∀ p ∉ A, o'.PreservesAt o (q i) p) ∨ ∀ p ∉ A, o'.PreservesAt (-o) (q i) p) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ChartedSpace H M) (_ : IsManifold I ∞ M) (_ : IsManifold I 1 M) (oM : Orientation I M)
      (j : W → M) (h : ι → Q → M), IsInPlace I I I K A q j h ∧ ∀ x ∉ K, o.PreservesAt oM j x := by
  classical
  rcases isEmpty_or_nonempty ι with hι' | ⟨⟨i₀⟩⟩
  · have hK0 : ∀ x, x ∉ K := fun x => hι hι' ▸ notMem_empty x
    exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, o, id, fun i => hι'.elim i,
      { isClosed := hK
        isLocalDiffeomorphAt := fun x _ => (Diffeomorph.refl I W ∞).isLocalDiffeomorph x
        injOn := injective_id.injOn
        isLocalDiffeomorph := fun i => hι'.elim i
        injective := fun {i} => hι'.elim i
        notMem := fun i => hι'.elim i
        apply_eq := fun i => hι'.elim i
        apply_ne := fun i => hι'.elim i
        cover := fun m => Or.inl ⟨m, hK0 m, rfl⟩ }, fun x _ => Orientation.preservesAt_id o x⟩
  obtain ⟨p₀, hp₀⟩ := hA'
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : Nonempty H := ⟨chartAt H p₀ p₀⟩
  have : Nonempty (ι × Q) := ⟨(i₀, p₀)⟩
  let _ := copiesChartedSpace ι H Q
  have : IsManifold I ∞ (ι × Q) := isManifold_copies
  have : IsManifold I 1 (ι × Q) := isManifold_copies
  let V : TopologicalSpace.Opens W := ⟨Kᶜ, hK.isOpen_compl⟩
  let x₀ : V := ⟨q i₀ p₀, hqK i₀ p₀ hp₀⟩
  let U : TopologicalSpace.Opens (ι × Q) := ⟨{n | n.2 ∉ A},
    hA.isOpen_compl.preimage continuous_snd⟩
  let g : ι × Q → V := fun n => if h : n.2 ∉ A then ⟨q n.1 n.2, hqK n.1 n.2 h⟩ else x₀
  have hg : ∀ n : ι × Q, n.2 ∉ A → (g n : W) = q n.1 n.2 := fun n hn => by
    simp only [g, dif_pos hn]
  have hgi : InjOn g U := fun n hn m hm h => by
    have h' := congrArg Subtype.val h
    rw [hg n hn, hg m hm] at h'
    exact Prod.ext (hqi _ _ _ hn _ hm h').1 (hqi _ _ _ hn _ hm h').2
  have hgc : ∀ i, ∀ p ∉ A, ∀ᶠ r in 𝓝 p, (g (i, r) : W) = q i r := fun i p hp => by
    filter_upwards [hA.isOpen_compl.mem_nhds hp] with r hr
    exact hg (i, r) hr
  have hgl : ∀ n ∈ U, IsLocalDiffeomorphAt I I ∞ g n := by
    rintro ⟨i, p⟩ hn
    have hval : IsLocalDiffeomorphAt I I ∞ (Subtype.val ∘ g) (i, p) :=
      isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorphAt_copy i p) (hq i p hn)
        (hgc i p hn)
    exact IsLocalDiffeomorphAt.of_comp_left
      (IsInducing.subtypeVal.continuousAt_iff.2 hval.contMDiffAt.continuousAt)
      (isLocalDiffeomorph_subtype_val V _) hval
  obtain ⟨D, hDU, hDV, hDg, hD⟩ := OpenGluing.exists_of_isLocalDiffeomorphAt (n := ∞) U g hgi hgl
  have : T2Space D.Space := by
    refine D.t2Space fun n x hn hx => ?_
    obtain ⟨i, p⟩ := n
    have hp : p ∈ A := by
      by_contra h
      exact hn (by rw [hDU]; exact h)
    obtain ⟨B, hB, C, hC, hBC⟩ := hsep i p hp x x.2
    obtain ⟨B', hB', hB'o, hxB'⟩ := mem_nhds_iff.1 hB
    obtain ⟨C', hC', hC'o, hpC'⟩ := mem_nhds_iff.1 hC
    refine ⟨{i} ×ˢ C', Subtype.val ⁻¹' B', (isOpen_discrete _).prod hC'o,
      hB'o.preimage continuous_subtype_val, ⟨rfl, hpC'⟩, hxB', ?_⟩
    rintro ⟨k, r⟩ ⟨hk, hr⟩ hrU hmem
    obtain rfl : k = i := hk
    rw [hDU] at hrU
    rw [hDg] at hmem
    have h2 : (g (k, r) : W) ∈ B' := hmem
    rw [hg _ hrU] at h2
    exact hBC r (hC' hr) hrU (hB' h2)
  have : IsManifold I ∞ D.Space := OpenGluing.isManifold hD
  have : IsManifold I 1 D.Space := IsManifold.of_le (n := ∞) (by simp)
  -- the orientation
  have hvald : ∀ x : V, IsLocalDiffeomorphAt I I 1 (Subtype.val : V → W) x :=
    isLocalDiffeomorph_subtype_val (n := 1) V
  have hsnd : ∀ n : ι × Q, IsLocalDiffeomorphAt I I 1 (Prod.snd : ι × Q → Q) n :=
    isLocalDiffeomorphAt_snd_copies
  let oV : Orientation I V := o.comap Subtype.val (fun x => (hvald x).contMDiffAt) fun x =>
    ((hvald x).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hoV : oV.Preserves o Subtype.val := Orientation.preserves_comap o _ _ _
  let oc : Orientation I (ι × Q) := o'.comap Prod.snd (fun n => (hsnd n).contMDiffAt) fun n =>
    ((hsnd n).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hoc : oc.Preserves o' Prod.snd := Orientation.preserves_comap o' _ _ _
  let pos : ι → Bool := fun i => decide (∀ p ∉ A, o'.PreservesAt o (q i) p)
  let oQ : Orientation I (ι × Q) := oc.signed
    ⟨fun n => pos n.1, (IsLocallyConstant.of_discrete pos).comp_continuous continuous_fst⟩
  have hoQ : ∀ n ∈ U, oQ.PreservesAt oV g n := by
    rintro ⟨i, p⟩ hn
    have hqd : MDifferentiableAt I I (q i) p := (hq i p hn).contMDiffAt.mdifferentiableAt (by simp)
    have hsd : MDifferentiableAt I I (Prod.snd : ι × Q → Q) (i, p) :=
      (hsnd (i, p)).contMDiffAt.mdifferentiableAt (by simp)
    have heq : q i ∘ Prod.snd =ᶠ[𝓝 (i, p)] Subtype.val ∘ g := by
      filter_upwards [((isOpen_discrete {i}).prod hA.isOpen_compl).mem_nhds
        (show (i, p) ∈ ({i} : Set ι) ×ˢ Aᶜ from ⟨rfl, hn⟩)]
      rintro ⟨k, r⟩ ⟨hk, hr⟩
      obtain rfl : k = i := hk
      exact (hg (k, r) hr).symm
    refine Orientation.PreservesAt.of_comp_left (g := Subtype.val) (hoV _) ?_
      ((hvald _).contMDiffAt.mdifferentiableAt (by simp))
      ((hgl _ hn).contMDiffAt.mdifferentiableAt (by simp))
    refine Orientation.PreservesAt.congr_of_eventuallyEq ?_ heq
    rw [Orientation.preservesAt_iff_carriesOrientation]
    have hsgn : oQ.toFun (i, p) = if pos i then oc.toFun (i, p) else (-oc).toFun (i, p) := rfl
    rw [hsgn]
    split_ifs with h
    · rw [← Orientation.preservesAt_iff_carriesOrientation]
      exact (of_decide_eq_true h p hn).comp (hoc _) hqd hsd
    · rw [← Orientation.preservesAt_iff_carriesOrientation]
      have h1 := Orientation.preservesAt_neg_neg_iff.2
        ((((ho i).resolve_left fun h' => h (decide_eq_true h')) p hn).comp (hoc _) hqd hsd)
      rwa [Orientation.neg_neg] at h1
  obtain ⟨oM, hol, hor⟩ := OpenGluing.exists_orientation
    ⟨fun x hx => (hD.1 x hx).of_le (by simp), fun y hy => (hD.2 y hy).of_le (by simp)⟩ oQ oV
    fun n hn => by
      rw [hDU] at hn
      rw [hDg]
      exact hoQ n hn
  have : SecondCountableTopology D.Space := D.secondCountableTopology
  let j : W → D.Space := fun x => if h : x ∉ K then D.inr ⟨x, h⟩ else D.inr x₀
  have hj : ∀ x (h : x ∉ K), j x = D.inr (⟨x, h⟩ : V) := fun x h => dif_pos h
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oM, j, fun i p => D.inl (i, p), ⟨hK, fun x hx => ?_, fun x hx y hy h => ?_,
      fun i p => ?_, fun {i k p r} h => ?_, hqK, fun i p hp => ?_, fun i p hp x hx h => ?_,
      fun m => ?_⟩, fun x hx => ?_⟩
  · exact isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_subtype_val V ⟨x, hx⟩)
      (OpenGluing.isLocalDiffeomorphAt_inr hD ⟨x, hx⟩) (Eventually.of_forall fun y => hj y y.2)
  · rw [hj x hx, hj y hy] at h
    exact congrArg Subtype.val (D.inr_injective h)
  · exact (isLocalDiffeomorphAt_copy i p).comp I _ (OpenGluing.isLocalDiffeomorphAt_inl hD (i, p))
  · exact Prod.mk.inj (D.inl_injective h)
  · rw [hj _ (hqK i p hp)]
    refine D.inl_eq_inr_iff.2 ⟨by rw [hDU]; exact hp, ?_⟩
    rw [hDg]
    exact Subtype.ext (hg (i, p) hp)
  · rw [hj x hx] at h
    have := (D.inl_eq_inr_iff.1 h.symm).1
    rw [hDU] at this
    exact this hp
  · obtain ⟨⟨i, p⟩ | x, rfl⟩ := D.surjective_proj m
    · by_cases hp : p ∈ A
      · exact Or.inr ⟨i, p, hp, rfl⟩
      · refine Or.inl ⟨q i p, hqK i p hp, ?_⟩
        rw [hj _ (hqK i p hp)]
        refine (D.inl_eq_inr_iff.2 ⟨by rw [hDU]; exact hp, ?_⟩).symm
        rw [hDg]
        exact Subtype.ext (hg (i, p) hp)
    · exact Or.inl ⟨x, x.2, hj x x.2⟩
  · have h1 : oV.PreservesAt oM (j ∘ Subtype.val) ⟨x, hx⟩ :=
      (hor ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun y => (hj y y.2).symm)
    exact Orientation.PreservesAt.of_comp_right (j := Subtype.val) (w := (⟨x, hx⟩ : V)) (hoV _) h1
      (((isLocalDiffeomorphAt_of_eventually_comp_eq (isLocalDiffeomorph_subtype_val V ⟨x, hx⟩)
        (OpenGluing.isLocalDiffeomorphAt_inr hD ⟨x, hx⟩)
          (Eventually.of_forall fun y => hj y y.2)).contMDiffAt).mdifferentiableAt (by simp))
      ((hvald _).contMDiffAt.mdifferentiableAt (by simp))

end Existence

end Manifold

end
