/-
The spines of a triangulation made by a slide.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.ClassStable
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.StarSlide
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.SlidChord
import Canon.Lemmas.StringNet.SphereSpace
import Canon.Lemmas.TuraevViro.ClosureGenus

/-!
# The spines after a slide

A slide gives a triangulation with the old spine, read by its labels, and a chord beside one of
its paths.  The triangles are a chorded disc, and without a branch of that path the old spine and
the chord are a full spine of the sphere.

## Main results

* `sphere_of_isSphereSpine`: every triangulation of the surface closes to a sphere with one.
* `isChordedDisc_slid`: the chorded disc of a slide.
* `exists_slid_star`: **the spine of the star.**
* `labelledEdges_image_pairEdges`: the old spine as labelled edges.
-/

open Set Function AbstractSimplicialComplex PreAbstractSimplicialComplex TriangulationB
open TuraevViro TuraevViro.Surfaces CombinatorialMapB
open AlgebraicTopology (eulerCharacteristic)
open scoped Manifold

noncomputable section

namespace ShortProofs.TuraevViroExtended

open DiscMoves

variable {N : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}
  {reversed : Bool} {ι : Type} {p : ι → N.carrier} {V : Type*} [LinearOrder V]

/-- When one triangulation of a connected surface closes to a sphere by a spine, each does. -/
theorem sphere_of_isSphereSpine [Fintype ι] [Nonempty ι] [T2Space S.carrier]
    [PreconnectedSpace S.carrier] {T : SurfaceTriangulation reversed S p}
    {Γ : Set T.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge}
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl) Γ)
    (T' : SurfaceTriangulation reversed S p) :
    (∀ d d', T'.closure.toMap.component d = T'.closure.toMap.component d') ∧
      ∀ d, T'.closure.toMap.componentEulerChar (T'.closure.toMap.component d) = 2 := by
  obtain ⟨e, -⟩ := hs.nonempty
  obtain ⟨d₀, -⟩ := T.closure.toMap.edge_surjective e
  have h := hs.eulerChar d₀
  have huniv : {d | T.closure.toMap.component d = T.closure.toMap.component d₀} = Set.univ :=
    Set.eq_univ_of_forall fun d => hs.component_eq d d₀
  rw [componentEulerChar, huniv, Set.image_univ, Set.image_univ, Set.image_univ,
    T.closure.toMap.vert_surjective.range_eq, T.closure.toMap.edge_surjective.range_eq,
    T.closure.toMap.face_surjective.range_eq, Set.ncard_univ, Set.ncard_univ, Set.ncard_univ] at h
  have : Finite T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
    Subtype.finite
  rw [Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card (α := ι)] at h
  push_cast at h
  have hχ : eulerCharacteristic S.carrier = 2 - Fintype.card ι := by
    rw [eulerCharacteristic_carrier T]
    linarith
  have hg := hasGenus_closure T' hχ
  exact ⟨fun d d' => ((StringNet.connected_and_componentEulerChar_of_hasGenus_zero hg d).1 d').symm,
    fun d => (StringNet.connected_and_componentEulerChar_of_hasGenus_zero hg d).2⟩

/-- **The old spine is named by its labels.** -/
theorem labelledEdges_image_pairEdges {n n' : ℕ} {K : PreAbstractSimplicialComplex (Fin n)}
    {K' : PreAbstractSimplicialComplex (Fin n')} {ρ : Fin n → V} {ρ' : Fin n' → V}
    (hρ : StrictMono ρ) (hρ' : StrictMono ρ') {ps : List (Fin n × Fin n)}
    {ps' : List (Fin n' × Fin n')}
    (e : (ps'.map fun p => (ρ' p.1, ρ' p.2)) = ps.map fun p => (ρ p.1, ρ p.2))
    (hps : ∀ p ∈ ps, p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K.faces)
    (hps' : ∀ p ∈ ps', p.1 ≠ p.2 ∧ {p.1, p.2} ∈ K'.faces) :
    labelledEdges K' ρ' ((fun x : K.OrdEdge => (ρ x.1.1, ρ x.1.2)) '' pairEdges K ps) =
      pairEdges K' ps' := by
  ext x'
  let d' : K'.Dart := ⟨x'.1, x'.2.1.ne, x'.2.2⟩
  have hd' : d'.edge = x' := Subtype.ext (congrArg Subtype.val (dif_pos x'.2.1 : d'.edge = _))
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨x, hx, ex⟩
    let d : K.Dart := ⟨x.1, x.2.1.ne, x.2.2⟩
    have hd : d.edge = x := Subtype.ext (congrArg Subtype.val (dif_pos x.2.1 : d.edge = _))
    obtain ⟨c, hc, h₁, h₂⟩ := exists_labelled_dart e hps' (hd.symm ▸ hx : d.edge ∈ pairEdges K ps)
    obtain rfl : c = d' := Subtype.ext (Prod.ext
      (hρ'.injective (h₁.trans (congrArg Prod.fst ex)))
      (hρ'.injective (h₂.trans (congrArg Prod.snd ex))))
    rwa [hd'] at hc
  · obtain ⟨d, hd, h₁, h₂⟩ := exists_labelled_dart e.symm hps (hd'.symm ▸ h :
      d'.edge ∈ pairEdges K' ps')
    have hlt : d.1.1 < d.1.2 := hρ.lt_iff_lt.1 (by rw [h₁, h₂]; exact hρ' x'.2.1)
    refine ⟨d.edge, hd, ?_⟩
    show (ρ d.edge.1.1, ρ d.edge.1.2) = _
    rw [show d.edge.1 = d.1 from congrArg Subtype.val (dif_pos hlt)]
    exact Prod.ext h₁ h₂

section Slid

variable {T T' : SurfaceTriangulation reversed S p} {ρ : Fin T.triangulation.numVertices → V}
  {ρ' : Fin T'.triangulation.numVertices → V} (hρ : StrictMono ρ) (hρ' : StrictMono ρ')
  {U : Type*} [DecidableEq U] {w : List U} {π : U → Fin T.triangulation.numVertices} {i j : U}
  {u u' : List U} {n k : ℕ} (hn : 0 < n)
  {π' : U ⊕ ChordNames n k → Fin T'.triangulation.numVertices}
  {D₁ D₂ : Finset (Finset (U ⊕ ChordNames n k))} {m : ℕ}
  {v : Fin (m + 1) → Fin T.triangulation.numVertices}
  {v' : Fin (m + 1) → Fin T'.triangulation.numVertices} (hv : Injective v)
  (hrot : w ~r i :: u ++ j :: u')
  (hrun : (i :: u ++ [j]).map π = List.ofFn v ∨ (i :: u ++ [j]).map π = (List.ofFn v).reverse)
  (hlab : ∀ a ∈ w, ρ' (π' (.inl a)) = ρ (π a)) (hv' : ∀ a, ρ' (v' a) = ρ (v a))

include hρ' hrot hrun hlab hv'

omit hρ' [LinearOrder V] [DecidableEq U] in
/-- The run beside the chord has the labels of the path. -/
theorem map_slid_path :
    ((((Sum.inl i : U ⊕ ChordNames n k) :: u.map Sum.inl) ++ [Sum.inl j]).map π').map ρ' =
        (List.ofFn v').map ρ' ∨
      ((((Sum.inl i : U ⊕ ChordNames n k) :: u.map Sum.inl) ++ [Sum.inl j]).map π').map ρ' =
        ((List.ofFn v').reverse).map ρ' := by
  have key : ((((Sum.inl i : U ⊕ ChordNames n k) :: u.map Sum.inl) ++ [Sum.inl j]).map π').map ρ' =
      ((i :: u ++ [j]).map π).map ρ := by
    rw [show ((Sum.inl i : U ⊕ ChordNames n k) :: u.map Sum.inl) ++ [Sum.inl j] =
      (i :: u ++ [j]).map Sum.inl by simp, List.map_map, List.map_map, List.map_map]
    refine List.map_congr_left fun a ha => hlab a (hrot.perm.mem_iff.2 ?_)
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha ⊢
    tauto
  have hv'' : (List.ofFn v').map ρ' = (List.ofFn v).map ρ := by
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext hv')
  rw [key, List.map_reverse, hv'', ← List.map_reverse]
  exact hrun.imp (congrArg _) (congrArg _)

omit [DecidableEq U] in
/-- The run beside the chord is the path. -/
theorem slid_path :
    (((Sum.inl i : U ⊕ ChordNames n k) :: u.map Sum.inl) ++ [Sum.inl j]).map π' = List.ofFn v' ∨
      (((Sum.inl i : U ⊕ ChordNames n k) :: u.map Sum.inl) ++ [Sum.inl j]).map π' =
        (List.ofFn v').reverse :=
  (map_slid_path hrot hrun hlab hv').imp (fun e => List.map_injective_iff.2 hρ'.injective e)
    fun e => List.map_injective_iff.2 hρ'.injective e

include hρ hn hv

omit hρ' hv' in
/-- **The triangles after a slide are a chorded disc.** -/
theorem isChordedDisc_slid (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) :
    let zs : List (U ⊕ ChordNames n k) := (List.finRange n).map fun a => .inr (.inl a)
    Disc (.inl i :: u.map .inl ++ .inl j :: zs.reverse) D₁ →
    Disc (.inl j :: u'.map .inl ++ .inl i :: zs) D₂ →
    (∀ t ∈ D₁, ∀ s ∈ D₂, ∀ x ∈ t, x ∈ s → x = .inl i ∨ x = .inl j ∨ x ∈ zs) →
    Disc (w.map .inl) (D₁ ∪ D₂) → IsImmersed π' (w.map .inl) (D₁ ∪ D₂) →
    (∀ s, s ∈ T'.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D₁ ∪ D₂, s ⊆ t.image π') →
    IsImmersed id (.inl i :: u.map .inl ++ .inl j :: zs.reverse) D₁ →
    IsImmersed id (.inl j :: u'.map .inl ++ .inl i :: zs) D₂ →
    IsChordedDisc T'.triangulation.complex.toPreAbstractSimplicialComplex π' (w.map .inl) (.inl i)
      (.inl j) (u.map .inl) (u'.map .inl) zs D₁ D₂ := by
  intro zs hd₁ hd₂ hmeet hdu himm hfaces hi₁ hi₂
  have hij : π i ≠ π j := by
    have hnd : ((i :: u ++ [j]).map π).Nodup := by
      rcases hrun with e | e <;> rw [e]
      exacts [List.nodup_ofFn_ofInjective hv, List.nodup_reverse.2 (List.nodup_ofFn_ofInjective hv)]
    rw [List.map_append, List.map_cons] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ List.mem_cons_self _ (by simp)
  have hi : i ∈ w := hrot.perm.mem_iff.2 (by simp)
  have hj : j ∈ w := hrot.perm.mem_iff.2 (by simp)
  refine ⟨by simpa using hrot.map (Sum.inl : U → U ⊕ ChordNames n k), hdu, hd₁, hd₂, hmeet, himm,
    hi₁, hi₂, hfaces, ?_, fun a b c hab hbc e => ?_,
    fun e => hij (hρ.injective (by rw [← hlab i hi, ← hlab j hj, e]))⟩
  · simp [zs, List.eq_nil_iff_forall_not_mem]
    exact ⟨0, hn⟩
  · rw [sides_map, List.mem_map] at hab hbc
    obtain ⟨⟨a, b⟩, hab, e₁⟩ := hab
    obtain ⟨⟨b', c⟩, hbc, e₂⟩ := hbc
    simp only [Prod.mk.injEq] at e₁ e₂
    obtain rfl : b = b' := Sum.inl_injective (e₁.2.trans e₂.1.symm)
    refine hturn a b c hab hbc (hρ.injective ?_)
    rw [← hlab a (mem_of_mem_sides hab).1, ← hlab c (mem_of_mem_sides hbc).2, e₁.1, e₂.2, e]

omit hn in
/-- **The spine of the star.**  A branch of the path, up to its end, has inner points of valency
two, ends which keep two other edges and edges between triangles, in the spine before the slide;
then the old spine and the chord without this branch are a full spine of the sphere. -/
theorem exists_slid_star [Fintype ι] [Nonempty ι] [T2Space S.carrier]
    [PreconnectedSpace S.carrier] {zs : List (U ⊕ ChordNames n k)}
    (h : IsChordedDisc T'.triangulation.complex.toPreAbstractSimplicialComplex π' (w.map .inl)
      (.inl i) (.inl j) (u.map .inl) (u'.map .inl) zs D₁ D₂)
    {D : Finset (Finset U)} (hd : Disc w D) (hπ : IsImmersed π w D)
    (hD : ∀ s, s ∈ T.triangulation.faces ↔ s.Nonempty ∧ ∃ t ∈ D, s ⊆ t.image π)
    (hs : IsSphereSpine T.closure.toMap (range Sum.inl)
      (pairEdges _ (sides (w.map π))))
    {x y : Fin T.triangulation.numVertices} {r : List (Fin T.triangulation.numVertices)}
    (hr : r ≠ []) (hsuf : x :: r ++ [y] <:+ List.ofFn v)
    (hval : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart, d.1.1 ∈ r →
      d.edge ∈ pairEdges _ (sides (w.map π)) → d.edge ∈ pairEdges _ (pairs (x :: r ++ [y])))
    (hends : ∀ z, z = x ∨ z = y →
      ∃ d₁ d₂ : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d₁ ≠ d₂ ∧ d₁.1.1 = z ∧ d₂.1.1 = z ∧
      (d₁.edge ∈ pairEdges _ (sides (w.map π)) ∧ d₁.edge ∉ pairEdges _ (pairs (x :: r ++ [y]))) ∧
      (d₂.edge ∈ pairEdges _ (sides (w.map π)) ∧ d₂.edge ∉ pairEdges _ (pairs (x :: r ++ [y]))))
    (hin : ∀ d : T.triangulation.complex.toPreAbstractSimplicialComplex.Dart,
      d.edge ∈ pairEdges _ (pairs (x :: r ++ [y])) → T.closure.toMap.face d ∈ range Sum.inl) :
    ∃ (x' : Fin T'.triangulation.numVertices) (r' : List (Fin T'.triangulation.numVertices))
      (y' : Fin T'.triangulation.numVertices), ρ' x' = ρ x ∧ r'.map ρ' = r.map ρ ∧ ρ' y' = ρ y ∧
      x' :: r' ++ [y'] <:+ List.ofFn v' ∧
      IsFullSpine T'.closure.toMap (range Sum.inl)
        (chordEdges _ π' (w.map .inl) (.inl i) (.inl j) zs \
          pairEdges _ (pairs (x' :: r' ++ [y']))) ∧
      IsSphereSpine T'.closure.toMap (range Sum.inl)
        (chordEdges _ π' (w.map .inl) (.inl i) (.inl j) zs \
          pairEdges _ (pairs (x' :: r' ++ [y']))) := by
  obtain ⟨pre, hpre⟩ := hsuf
  have hv'' : (List.ofFn v').map ρ' = pre.map ρ ++ ((x :: r) ++ [y]).map ρ := by
    rw [← List.map_append, hpre, List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext hv')
  obtain ⟨pre', q, eq, -, hq⟩ := List.map_eq_append_iff.1 hv''
  rw [List.map_append, List.map_cons, List.map_eq_append_iff] at hq
  obtain ⟨q₁, q₂, rfl, h₁, h₂⟩ := hq
  obtain ⟨x', r', rfl, hx', hr'⟩ := List.map_eq_cons_iff.1 h₁
  obtain ⟨y', q₃, rfl, hy', hq₃⟩ := List.map_eq_cons_iff.1 h₂
  obtain rfl := List.map_eq_nil_iff.1 hq₃
  have hrun' := slid_path hρ' hrot hrun hlab hv'
  have hsuf' : x' :: r' ++ [y'] <:+ List.ofFn v' := ⟨pre', eq.symm⟩
  have hv'inj : Injective v' := fun a b e =>
    hv (hρ.injective (by rw [← hv' a, ← hv' b, e]))
  obtain ⟨hconn, hχ⟩ := sphere_of_isSphereSpine hs T'
  refine ⟨x', r', y', hx', hr', hy', hsuf', h.isSphereSpine_of_labels T.closure hd hπ hD T'.closure
    Sum.inl_injective hρ.injective hρ'.injective hlab hs hconn hχ ?_ hx' hy' hr' hr ?_ hval hends
    hin⟩
  · rcases hrun' with e | e <;> rw [e]
    exacts [List.nodup_ofFn_ofInjective hv'inj,
      List.nodup_reverse.2 (List.nodup_ofFn_ofInjective hv'inj)]
  · rcases hrun' with e | e <;> rw [e]
    · exact Or.inl hsuf'
    · exact Or.inr (by rwa [List.reverse_reverse])

end Slid

end ShortProofs.TuraevViroExtended
