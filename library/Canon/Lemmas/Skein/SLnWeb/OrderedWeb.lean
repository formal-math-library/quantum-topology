/-
The stated n-webs of the source, with cyclic orders as data, and those of the library.
-/
import Canon.Lemmas.Skein.SLnWeb.Framings

/-!
# Stated `n`-webs with cyclic orders as data

In the source the half-edges at every vertex of an `n`-web carry a cyclic order, which has nothing
to do with the directions in which they leave, and the framing is a vector field.  In the library
the half-edges leave in different directions, seen along the framing, and these give the cyclic
order.  Here are the webs of the source as they are defined there, and their isotopy classes.

For its diagrams the source brings a web into a position in which the half-edges leave
counterclockwise in their cyclic order.  The webs of the library are the webs in this position, and
their isotopies are the isotopies through such webs.  If half-edges are allowed to pass over each
other on the way, then a crossing in front of a vertex can be taken away
(`Skein.WebPicture.exists_isotopic_not_isotopic`), against the relations of the source
(`Skein.OrderedWeb.twist_smul_eq_of_isotopic_univ`).

## Main definitions

* `Skein.OrderedWeb I S n`: the stated `n`-webs of the source.
* `Skein.OrderedWeb.Isotopic A`: isotopy through webs of the set `A`.
* `Skein.OrderedWeb.IsCounterclockwise o P`: the half-edges of `P` leave counterclockwise in their
  cyclic orders.
* `Skein.OrderedWeb.toFramedWeb P`: the web of the library.

## Main result

* `Skein.OrderedWeb.exists_equiv_isotopyClasses`: the isotopy classes are the same.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}

variable (I S) in
/-- A **stated `n`-web with cyclic orders as data**: a finite union of oriented circles and of a
finite directed graph in the thickened surface `S × ℝ`, whose vertices are end points on the walls
`∂S × ℝ` and `n`-valent sinks and sources in the interior, with

* a framing, which is a continuous vector field along the web and transversal to it, upward vertical
  at the end points,
* distinct heights of the end points on each wall,
* a cyclic order of the half-edges at every `n`-valent vertex, whatever their directions, and
* a state in `Fin n` at every end point.

A half-edge is given by its vertex and by the points of its edge.

See more: le-yu-quantum-traces-sl p.28 -/
@[ext]
structure OrderedWeb (n : ℕ) where
  /-- The points, with the positive tangent vectors and the framing there. -/
  points : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
  /-- The `n`-valent vertices. -/
  vertices : Set (S × ℝ)
  /-- The end points with each state. -/
  states : Fin n → Set (S × ℝ)
  /-- The cyclic orders of the half-edges at the vertices: the pairs of a half-edge and the next
  one. -/
  orders : Set (((S × ℝ) × Set (S × ℝ)) × ((S × ℝ) × Set (S × ℝ)))
  /-- The data are those of parametrised circles and edges. -/
  exists_param : ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
    (τ : Equiv.Perm (Fin nE × Bool)), IsLooseWebParam n c e ∧ IsCyclicOrder e τ ∧
      points = webPoints c e ∧ vertices = webVertices e ∧ states = webStates e s ∧
        orders = webOrders e τ

namespace OrderedWeb

/-- The circles `c` and edges `e` with the states `s` and the cyclic orders `τ` parametrise the web
`P`. -/
def IsParam (P : OrderedWeb I S n) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
    (τ : Equiv.Perm (Fin nE × Bool)) : Prop :=
  IsLooseWebParam n c e ∧ IsCyclicOrder e τ ∧ P.points = webPoints c e ∧
    P.vertices = webVertices e ∧ P.states = webStates e s ∧ P.orders = webOrders e τ

/-- One isotopy step: `P` and `P'` are the ends of a family of webs of `A` with parameter `u` in
`[0, 1]`, as in `Skein.FramedWeb.Deformation`.  The half-edges keep their cyclic orders. -/
def Deformation (A : Set (OrderedWeb I S n)) (P P' : OrderedWeb I S n) : Prop :=
  ∃ (nC nE : ℕ) (c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Fin nE → Bool → Fin n) (τ : Equiv.Perm (Fin nE × Bool)),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => c p.1 i p.2) ∧
    (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ Q ∈ A, Q.IsParam (c u) (e u) s τ) ∧
    P.IsParam (c 0) (e 0) s τ ∧ P'.IsParam (c 1) (e 1) s τ

/-- Two webs are isotopic through webs of `A` if they are joined by a chain of families of webs of
`A`. -/
def Isotopic (A : Set (OrderedWeb I S n)) : OrderedWeb I S n → OrderedWeb I S n → Prop :=
  Relation.EqvGen (Deformation A)

variable [FiniteDimensional ℝ E]

/-- The half-edges at every vertex of the web `P` leave counterclockwise in their cyclic order, seen
from the tip of the framing, and in different directions in this view.  If the framing is upward
vertical, then this is the orientation of the surface. -/
def IsCounterclockwise (o : Manifold.Orientation I S) (P : OrderedWeb I S n) : Prop :=
  ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin nE → Bool → Fin n)
    (τ : Equiv.Perm (Fin nE × Bool)),
    IsWebParam n c e ∧ P.IsParam c e s τ ∧ Skein.IsCounterclockwise o e τ

variable {o : Manifold.Orientation I S}

/-- The web of the library with the same points, vertices, end points and states as a web whose
half-edges leave counterclockwise. -/
def toFramedWeb (P : {P : OrderedWeb I S n // P.IsCounterclockwise o}) : FramedWeb I S n where
  frames := freeFraming P.1.points
  vertices := P.1.vertices
  states := P.1.states
  exists_param := by
    obtain ⟨nC, nE, c, e, s, τ, h, ⟨-, -, h1, h2, h3, -⟩, -⟩ := P.2
    exact ⟨nC, nE, c, e, s, h, by rw [h1, freeFraming_webPoints], h2, h3⟩

variable {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
  {τ : Equiv.Perm (Fin nE × Bool)} {P P' : OrderedWeb I S n}

omit [FiniteDimensional ℝ E] in
/-- The web with a given parametrisation. -/
theorem exists_isParam (h : IsLooseWebParam n c e) (s : Fin nE → Bool → Fin n)
    (hτ : IsCyclicOrder e τ) : ∃ P : OrderedWeb I S n, P.IsParam c e s τ :=
  ⟨⟨webPoints c e, webVertices e, webStates e s, webOrders e τ, nC, nE, c, e, s, τ, h, hτ, rfl, rfl,
    rfl, rfl⟩, h, hτ, rfl, rfl, rfl, rfl⟩

/-- In a family of webs of the library the half-edges always leave counterclockwise in the same
cyclic orders. -/
theorem deformation_of_family [T2Space S] (hE : Module.finrank ℝ E = 2)
    {c : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {e : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (c p.1 i p.2).proj) ∧
      Continuous fun p : ℝ × ℝ => c p.1 i p.2)
    (he : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (e p.1 j p.2).proj)
        (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun p : ℝ × ℝ => e p.1 j p.2) (univ ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (c u) (e u)) (hτ : Skein.IsCounterclockwise o (e 0) τ)
    (hP : P.IsParam (c 0) (e 0) s τ) (hP' : P'.IsParam (c 1) (e 1) s τ) :
    Deformation {P | P.IsCounterclockwise o} P P' := by
  refine ⟨nC, nE, c, e, s, τ, hc, he, fun u hu => ?_, hP, hP'⟩
  have h1 := hτ.of_family hE he h hu
  obtain ⟨Q, hQ⟩ := exists_isParam (isWebParam_iff_isLooseWebParam.1 (h u hu)).1 s h1.1
  exact ⟨Q, ⟨nC, nE, _, _, s, τ, h u hu, hQ, h1⟩, hQ⟩

/-- Webs that give the same web of the library are isotopic. -/
theorem deformation_of_toFramedWeb_eq [T2Space S] (hE : Module.finrank ℝ E = 2)
    {P P' : {P : OrderedWeb I S n // P.IsCounterclockwise o}} (h : toFramedWeb P = toFramedWeb P') :
    Deformation {P | P.IsCounterclockwise o} P.1 P'.1 := by
  obtain ⟨nC, nE, c, e, s, τ, hce, hP, hτ⟩ := P.2
  obtain ⟨nC', nE', c', e', s', τ', hce', hP', hτ'⟩ := P'.2
  have hf : webFrames c e = webFrames c' e' := by
    rw [← freeFraming_webPoints, ← freeFraming_webPoints, ← hP.2.2.1, ← hP'.2.2.1]
    exact congrArg FramedWeb.frames h
  have hv : webVertices e = webVertices e' := by
    rw [← hP.2.2.2.1, ← hP'.2.2.2.1]
    exact congrArg FramedWeb.vertices h
  obtain ⟨C, F, hC, hF, hw, rfl, rfl, hpts, hend⟩ := hce.exists_family_of_frames_eq hce' hf hv
  have h1 := hw 1 (right_mem_Icc.2 zero_le_one)
  have hτ1 := hτ.of_family hE hF hw (right_mem_Icc.2 zero_le_one)
  have hv1 : webVertices (F 1) = webVertices (F 0) := by simp only [webVertices, hend]
  refine deformation_of_family hE hC hF hw hτ hP ⟨(isWebParam_iff_isLooseWebParam.1 h1).1, hτ1.1,
    hP'.2.2.1.trans hpts.symm, ?_, ?_, ?_⟩
  · rw [hv1, hv, hP'.2.2.2.1]
  · rw [← show P.1.states = P'.1.states from congrArg FramedWeb.states h, hP.2.2.2.2.1]
    funext k
    simp only [webStates, hend]
  · rw [hP'.2.2.2.2.2]
    exact hce'.webOrders_eq hE h1 (by rw [← freeFraming_webPoints, ← hpts, freeFraming_webPoints])
      (hv.symm.trans hv1.symm) hτ' hτ1

/-- A web of the library comes from the web with the cyclic orders in which its half-edges leave. -/
theorem exists_toFramedWeb_eq {W : FramedWeb I S n} (h : IsWebParam n c e)
    (hτ : Skein.IsCounterclockwise o e τ) (h1 : W.frames = webFrames c e)
    (h2 : W.vertices = webVertices e) (h3 : W.states = webStates e s) :
    ∃ P : {P : OrderedWeb I S n // P.IsCounterclockwise o},
      toFramedWeb P = W ∧ P.1.IsParam c e s τ := by
  obtain ⟨P, hP⟩ := exists_isParam (isWebParam_iff_isLooseWebParam.1 h).1 s hτ.1
  refine ⟨⟨P, nC, nE, c, e, s, τ, h, hP, hτ⟩, FramedWeb.ext ?_ ?_ ?_, hP⟩
  · rw [h1, ← freeFraming_webPoints, ← hP.2.2.1]
    rfl
  · exact hP.2.2.2.1.trans h2.symm
  · exact hP.2.2.2.2.1.trans h3.symm

/-- Every web of the library comes from a web with cyclic orders. -/
theorem surjective_toFramedWeb (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (n : ℕ) : Function.Surjective
      (toFramedWeb : {P : OrderedWeb I S n // P.IsCounterclockwise o} → FramedWeb I S n) := by
  intro W
  obtain ⟨nC, nE, c, e, s, h, h1, h2, h3⟩ := W.exists_param
  obtain ⟨τ, hτ⟩ := h.exists_isCounterclockwise hE o
  obtain ⟨P, hP, -⟩ := exists_toFramedWeb_eq h hτ h1 h2 h3
  exact ⟨P, hP⟩

/-- **Isotopies of webs of the library are isotopies through webs whose half-edges leave
counterclockwise.** -/
theorem isotopic_toFramedWeb_iff [T2Space S] (hE : Module.finrank ℝ E = 2)
    (P P' : {P : OrderedWeb I S n // P.IsCounterclockwise o}) :
    (toFramedWeb P).Isotopic (toFramedWeb P') ↔
      Isotopic {P | P.IsCounterclockwise o} P.1 P'.1 := by
  constructor
  · suffices h : ∀ W W' : FramedWeb I S n, W.Isotopic W' →
        ∀ P P' : {P : OrderedWeb I S n // P.IsCounterclockwise o}, toFramedWeb P = W →
          toFramedWeb P' = W' → Isotopic {P | P.IsCounterclockwise o} P.1 P'.1 from
      fun h' => h _ _ h' P P' rfl rfl
    intro W W' h
    induction h with
    | rel W W' h =>
      intro P P' hP hP'
      obtain ⟨nC, nE, c, e, s, hc, he, hw, h1, h2, h3, h4, h5, h6⟩ := h
      have hw0 := hw 0 (left_mem_Icc.2 zero_le_one)
      obtain ⟨τ, hτ⟩ := hw0.exists_isCounterclockwise hE o
      obtain ⟨Q, hQ, hQ0⟩ := exists_toFramedWeb_eq hw0 hτ h1 h2 h3
      obtain ⟨Q', hQ', hQ1⟩ := exists_toFramedWeb_eq (hw 1 (right_mem_Icc.2 zero_le_one))
        (hτ.of_family hE he hw (right_mem_Icc.2 zero_le_one)) h4 h5 h6
      exact .trans _ _ _ (.rel _ _ (deformation_of_toFramedWeb_eq hE (hP.trans hQ.symm)))
        (.trans _ _ _ (.rel _ _ (deformation_of_family hE hc he hw hτ hQ0 hQ1))
          (.rel _ _ (deformation_of_toFramedWeb_eq hE (hQ'.trans hP'.symm))))
    | refl W => exact fun P P' h h' => .rel _ _ (deformation_of_toFramedWeb_eq hE (h.trans h'.symm))
    | symm W W' _ ih => exact fun P P' h h' => (ih P' P h' h).symm
    | trans W W₁ W' _ _ ih ih' =>
      intro P P' h h'
      obtain ⟨P₁, h₁⟩ := surjective_toFramedWeb hE o n W₁
      exact (ih P P₁ h h₁).trans _ _ _ (ih' P₁ P' h₁ h')
  · suffices h : ∀ Q Q', Isotopic {P | P.IsCounterclockwise o} Q Q' →
        (Q.IsCounterclockwise o ↔ Q'.IsCounterclockwise o) ∧
          ∀ hQ hQ', (toFramedWeb ⟨Q, hQ⟩).Isotopic (toFramedWeb (o := o) ⟨Q', hQ'⟩) from
      fun h' => (h _ _ h').2 P.2 P'.2
    intro Q Q' h
    induction h with
    | rel Q Q' h =>
      obtain ⟨nC, nE, c, e, s, τ, hc, he, hA, h0, h1⟩ := h
      have heq : ∀ {u : ℝ} {Q : OrderedWeb I S n}, u ∈ Icc (0 : ℝ) 1 → Q.IsParam (c u) (e u) s τ →
          Q.IsCounterclockwise o := fun {u Q} hu hQ => by
        obtain ⟨R, hR, hR'⟩ := hA u hu
        have : Q = R := OrderedWeb.ext (hQ.2.2.1.trans hR'.2.2.1.symm)
          (hQ.2.2.2.1.trans hR'.2.2.2.1.symm) (hQ.2.2.2.2.1.trans hR'.2.2.2.2.1.symm)
          (hQ.2.2.2.2.2.trans hR'.2.2.2.2.2.symm)
        exact this ▸ hR
      refine ⟨iff_of_true (heq (left_mem_Icc.2 zero_le_one) h0)
        (heq (right_mem_Icc.2 zero_le_one) h1), fun hQ hQ' =>
          .rel _ _ ⟨nC, nE, c, e, s, hc, he, fun u hu => ?_, ?_⟩⟩
      · obtain ⟨R, ⟨nC', nE', c', e', s', τ', h', hR, -⟩, hR'⟩ := hA u hu
        refine hR'.1.isWebParam_of_frames_eq h' ?_ (hR'.2.2.2.1.symm.trans hR.2.2.2.1)
        rw [← freeFraming_webPoints, ← freeFraming_webPoints, ← hR'.2.2.1, hR.2.2.1]
      · exact ⟨by rw [← freeFraming_webPoints, ← h0.2.2.1]; rfl, h0.2.2.2.1, h0.2.2.2.2.1,
          by rw [← freeFraming_webPoints, ← h1.2.2.1]; rfl, h1.2.2.2.1, h1.2.2.2.2.1⟩
    | refl Q => exact ⟨Iff.rfl, fun _ _ => .refl _⟩
    | symm Q Q' _ ih => exact ⟨ih.1.symm, fun hQ hQ' => (ih.2 hQ' hQ).symm⟩
    | trans Q R Q' _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hQ hQ' =>
        (ih.2 hQ (ih.1.1 hQ)).trans _ _ _ (ih'.2 (ih.1.1 hQ) hQ')⟩

/-- **Every web can be brought into a position in which its half-edges leave counterclockwise** in
their cyclic orders, with the same vertices, end points and states. -/
theorem exists_isotopic_isCounterclockwise [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (P : OrderedWeb I S n) :
    ∃ P' : OrderedWeb I S n, P'.IsCounterclockwise o ∧ Isotopic univ P P' ∧
      P'.vertices = P.vertices ∧ P'.states = P.states := by
  obtain ⟨nC, nE, c, e, s, τ, h, hτ, h1, h2, h3, h4⟩ := P.exists_param
  obtain ⟨V, hV⟩ := h.exists_areViews hE o
  obtain ⟨e', hm, hw, hV'⟩ := h.exists_hasCyclicOrder hE hV.surjective hτ
  have hτ' : ∀ {e' : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)},
      (∀ x, endFrame e' x = endFrame e x) → IsCyclicOrder e' τ := fun he x y => by
    rw [hτ, he, he]
  obtain ⟨P', hP'⟩ := exists_isParam (isWebParam_iff_isLooseWebParam.1 hw).1 s (hτ' hm.endFrame_eq)
  refine ⟨P', ⟨nC, nE, c, e', s, τ, hw, hP', hP'.2.1, V, fun x hx => ?_, hV'⟩, .rel _ _ ?_, ?_, ?_⟩
  · rw [hm.endFrame_eq] at hx ⊢
    exact hV x hx
  · obtain ⟨F, hF, rfl, rfl, hFl⟩ := hm
    refine ⟨nC, nE, fun _ => c, F, s, τ, fun i => ⟨(contMDiffOn_univ.1 (h.1 i).1.1).comp
      contDiff_snd.contMDiff, (continuousOn_univ.1 (h.1 i).1.2.1).comp continuous_snd⟩, hF,
      fun u hu => ?_, ⟨h, hτ, h1, h2, h3, h4⟩, hP'⟩
    obtain ⟨Q, hQ⟩ := exists_isParam (hFl u hu).1 s (hτ' (hFl u hu).2)
    exact ⟨Q, trivial, hQ⟩
  · rw [hP'.2.2.2.1, h2]
    simp only [webVertices, hm.endFrame_eq]
  · rw [hP'.2.2.2.2.1, h3]
    funext k
    simp only [webStates, hm.endFrame_eq]

/-- **The stated `n`-webs of the source and of the library have the same isotopy classes.** -/
theorem exists_equiv_isotopyClasses [T2Space S] (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I S) (n : ℕ) :
    ∃ Φ : Quot (fun P P' : {P : OrderedWeb I S n // P.IsCounterclockwise o} =>
          Isotopic {P | P.IsCounterclockwise o} P.1 P'.1) ≃
        Quot (fun W W' : FramedWeb I S n => W.Isotopic W'),
      ∀ P, Φ (Quot.mk _ P) = Quot.mk _ (toFramedWeb P) := by
  refine ⟨Equiv.ofBijective (Quot.map toFramedWeb fun P P' => (isotopic_toFramedWeb_iff hE P P').2)
    ⟨?_, ?_⟩, fun P => rfl⟩
  · rintro ⟨P⟩ ⟨P'⟩ h
    exact Quot.sound ((isotopic_toFramedWeb_iff hE P P').1
      ((Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eq.1 h)))
  · rintro ⟨W⟩
    obtain ⟨P, rfl⟩ := surjective_toFramedWeb hE o n W
    exact ⟨Quot.mk _ P, rfl⟩

end OrderedWeb

end Skein

end
