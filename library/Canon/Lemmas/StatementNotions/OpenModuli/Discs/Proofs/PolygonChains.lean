/-
Chains of filling systems on polygons into which small discs are fed.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.StripCells
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.UpperFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Unions

/-!
# Chains of filling systems on polygons

A disc with at most three open boundaries has one filling system only. If it is fed into a polygon
with a chain of filling systems, the result is a polygon with the same chain of filling systems.

## Main definitions

* `StatementNotions.OpenModuli.Universal.IsPolygonChain`: chains of filling systems on polygons with
  marked sides.

## Main results

* `StatementNotions.OpenModuli.Universal.IsPolygonChain.between_comp`: a small disc fed into a
  polygon.
* `StatementNotions.OpenModuli.Universal.IsPolygonChain.exists_isCell`: cells on thick polygons.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily

/-- The component of a simply connected space is simply connected. -/
theorem simplyConnectedSpace_connectedComponent {S : Type*} [TopologicalSpace S]
    [SimplyConnectedSpace S] (x : S) : SimplyConnectedSpace (connectedComponent x) := by
  rw [PreconnectedSpace.connectedComponent_eq_univ x]
  exact (Homeomorph.Set.univ S).toHomotopyEquiv.simplyConnectedSpace

variable {L : Type u} {V P : Type}

/-- In a disc with several open boundaries none of them is followed by itself. -/
theorem SurfaceFamily.next_ne {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
    [SimplyConnectedSpace X.carrier] {e e' : Fin α.numOpen ⊕ Fin β.numOpen} (h : e ≠ e')
    (k : Fin α.numOpen ⊕ Fin β.numOpen) : X.next k ≠ k :=
  isCycleOn_next.apply_ne (Finset.univ_nontrivial_iff.2 ⟨e, e', h⟩) (Finset.mem_univ k)

/-- The surfaces of one component of the moduli of filling systems are polygons with given marks, or
none of them is. -/
theorem FlaggedFamily.isPolygon_iff_of_joined {T : OrientationTheory L} [Preorder P]
    {α β : OpenBoundary L} {v : Fin α.1.numOpen ⊕ Fin β.1.numOpen → Bool → V}
    {x y : FlaggedFamily T α.1 β.1 0 P} (h : (flagSystem T).joined α β (.of P) x y) :
    x.surface.IsPolygon v ↔ y.surface.IsPolygon v := by
  refine iff_of_joined (Q := fun x => x.surface.IsPolygon v) (fun {n x y φ} h hx => ?_)
    (fun x θ => ?_) h
  · obtain ⟨h, -⟩ := h
    refine hx.of_surjective (f := id) h.isEmbeddingFamily h.surjective fun e b z => ?_
    rcases e with k | k
    exacts [(h.incoming k b z).symm, (h.outgoing k b z).symm]
  · exact ⟨fun h => ⟨h.1, fun {e e' s s'} he => (congrFun (x.surface.side_comap θ e) s).symm.trans
      ((h.side_eq he).trans (congrFun (x.surface.side_comap θ e') s'))⟩, fun h => h.comap θ⟩

namespace Universal

open ChainDGCategory DGSymmetricMonoidalCategory OrientedCategory

section Ring

variable {K : Type u} [CommRing K] {d : ℤ}

/-- Chains of filling systems after a surface with one filling system. -/
theorem exists_vertex_comp_chains {T : OrientationTheory L} [PartialOrder P]
    {X Y R : ChainCategory (fillingFlags T) K d} (η : P →o Fin (0 + 1))
    (v : FlaggedFamily T X.boundary.1 Y.boundary.1 0 (Fin (0 + 1)))
    (y : FlaggedFamily T Y.boundary.1 R.boundary.1 0 P) :
    ∃ (z : FlaggedFamily T X.boundary.1 R.boundary.1 0 P) (i : _) (j : _),
      (v.pull id η).IsComposite y z i j ∧
        ∀ c, (vertex v : X ⟶ Y) ≫ (y.chains K d c : Y ⟶ R) = z.chains K d c := by
  obtain ⟨z, i, j, h⟩ := (v.pull id η).exists_isComposite y
  exact ⟨z, i, j, h, (v.pull id η).comp_chains K d (((flagSystem T).joined _ _ _).refl _) h⟩

variable {X Y Z R : ChainCategory (fillingFlags (orientationTheory L)) K d} [PartialOrder P]
  {c : (ofSSet (nerve (ULift.{u} P))).Chains K 0} {v v' w w' : ℕ → Bool → V}

variable (c) in
/-- The chain `c` of filling systems on a polygon with marked sides and with at least two incoming
boundaries. The filling systems are all those that contain one of them. -/
def IsPolygonChain (v w : ℕ → Bool → V) (f : X ⟶ Y) : Prop :=
  2 ≤ X.boundary.1.numOpen ∧
    ∃ x : FlaggedFamily (orientationTheory L) X.boundary.1 Y.boundary.1 0 P,
      x.surface.IsPolygon (endMarks v w) ∧ x.IsUpper ∧ f = x.chains K d c

namespace IsPolygonChain

/-- Strips glued to the incoming boundaries. -/
theorem strips_comp {f : Y ⟶ R} (hf : IsPolygonChain c w w' f)
    (e : BoundaryIso X.boundary.1 Y.boundary.1) (hv : ∀ i : Fin _, v i = w (e.intervals i)) :
    IsPolygonChain c v w' (strips e ≫ f) := by
  obtain ⟨hY, x, hx, hx', rfl⟩ := hf
  obtain ⟨s, hs, es⟩ := exists_strips_eq_vertex (K := K) (d := d) e
  let η : P →o Fin (0 + 1) := ⟨fun _ => 0, monotone_const⟩
  obtain ⟨z, i, j, h, hz⟩ := exists_vertex_comp_chains (K := K) (d := d) η s x
  have hs' := hs.pull id η
  have := hx.simplyConnectedSpace
  refine ⟨hY.trans_eq (Fin.equiv_iff_eq.1 ⟨e.intervals⟩).symm, z, ?_,
    hx'.comp h hs'.flag_eq (fun p => (hs'.1.components p).1)
      simplyConnectedSpace_connectedComponent (fun k => ?_) fun k => ?_, by rw [es]; exact hz c⟩
  · convert! h.1.isPolygon_right hs'.1 hx using 1
    exact funext fun k => by rcases k with k | k; exacts [hv k, rfl]
  · obtain ⟨k, rfl⟩ := e.intervals.surjective k
    rw [(hs'.1.next_eq k).2]
    exact Sum.inl_ne_inr
  · exact next_ne (e := .inl ⟨0, by omega⟩) (e' := .inl ⟨1, by omega⟩) (by simp) _

/-- A disc with at most three boundaries fed into the last incoming boundary. -/
theorem fed {f : X ⟶ Y} (hf : IsVertex v v' f) (hX : 0 < X.boundary.1.numOpen)
    (hX' : X.boundary.1.numOpen ≤ 2) (hY : Y.boundary.1.numOpen = 1) {g : tensorObj Z Y ⟶ R}
    (hg : IsPolygonChain c w w' g)
    (hvw : ∀ (e : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) s
      (e' : Fin (Z.boundary.1.union Y.boundary.1).numOpen ⊕ Fin R.boundary.1.numOpen) s',
        endMarks v v' e s = endMarks w w' e' s' → ∃ t, v' 0 t = endMarks v v' e s ∧
          w Z.boundary.1.numOpen t = endMarks v v' e s) :
    IsPolygonChain c (fedMarks Z.boundary.1.numOpen v w) w' (tensorHom (𝟙 Z) f ≫ g) := by
  obtain ⟨x, hx, rfl⟩ := hf
  obtain ⟨hZ : 2 ≤ Z.boundary.1.numOpen + Y.boundary.1.numOpen, y, hy, hy', rfl⟩ := hg
  replace hZ : 0 < Z.boundary.1.numOpen := by omega
  obtain ⟨s, u, i₁, j₁, hs, hu, eu⟩ := exists_tensorHom_vertex (K := K) (d := d) (Z := Z) x
  let η : P →o Fin (0 + 1) := ⟨fun _ => 0, monotone_const⟩
  obtain ⟨z, i, j, h, hz⟩ := exists_vertex_comp_chains (K := K) (d := d) (X := tensorObj Z X)
    (Y := tensorObj Z Y) η u y
  have hs' := hs.pull id η
  have hu' := hu.pull id η
  have hx' := (FlaggedFamily.isDisc_pull x id η).2 hx
  have := hx'.isPolygon.simplyConnectedSpace
  have := hy.simplyConnectedSpace
  let o : Fin Y.boundary.1.numOpen := ⟨0, hY ▸ one_pos⟩
  have : Nonempty (Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) := ⟨.inr o⟩
  have h1 : ∀ k, (u.pull id η).flag k = univ := fun k => by
    rw [hu'.2.2, hs'.flag_eq, hx'.flag_eq_leastArcs (by omega), leastArcs_eq_univ (by omega),
      image_univ, image_univ, hu'.1.range_arcs_union]
  have h2 : ∀ k : Fin (Z.boundary.1.numOpen + Y.boundary.1.numOpen),
      (u.pull id η).surface.next (.inr k) ≠ .inr k := by
    refine Fin.addCases (fun k h3 => ?_) fun k h3 => ?_
    · have h4 : (s.pull id η).surface.next (.inr k) = .inl k := (hs'.1.next_eq k).2
      have h5 := hu'.1.next_left (.inr k)
      rw [h4] at h5
      exact Sum.inl_ne_inr (h5.symm.trans h3)
    · exact next_ne (e := .inl ⟨0, hX⟩) (e' := .inr o) Sum.inl_ne_inr (.inr k)
        (Sum.map_injective.2 ⟨Fin.natAdd_injective _ _, Fin.natAdd_injective _ _⟩
          ((hu'.1.next_right (.inr k)).symm.trans h3))
  refine ⟨Nat.add_le_add hZ hX, z, (congrArg z.surface.IsPolygon
    (funext fun k => elim_endMarks k)).mp (hx'.isPolygon.glue hy (hu'.1.isGluedAt hs'.1 h.1 o
      fun k => Fin.ext (Nat.lt_one_iff.1 (k.2.trans_eq hY))) hvw), hy'.comp h h1
        (hu'.1.simplyConnectedSpace (fun p => (hs'.1.components p).1)
          simplyConnectedSpace_connectedComponent) simplyConnectedSpace_connectedComponent h2
            fun k => ?_, by rw [eu]; exact hz c⟩
  exact next_ne (e := .inl (Fin.castAdd _ ⟨0, hZ⟩)) (e' := .inl (Fin.natAdd _ o))
    (fun h => hZ.ne (congrArg Fin.val (Sum.inl_injective h))) _

/-- Morphisms that agree with the chain of a polygon. -/
theorem of_agree {a b a' b' : List (L × L)} {f : (sequence a : ChainCategory _ K d) ⟶ sequence b}
    {f' : (sequence a' : ChainCategory _ K d) ⟶ sequence b'} (h : Agree f f')
    (hf : IsPolygonChain c v w f') : IsPolygonChain c v w f := by
  obtain ⟨rfl, rfl, h⟩ := h
  rwa [Agree.eq ⟨rfl, rfl, h⟩]

/-- **A disc with at most three boundaries** fed into an incoming interval. -/
theorem between_comp {a b e : List (L × L)} {y : L × L} (ha : 0 < a.length) (ha' : a.length ≤ 2)
    {f : sequence a ⟶ sequence [y]} (hf : IsVertex v v' f) {g : sequence ((b ++ [y]) ++ e) ⟶ R}
    (hg : IsPolygonChain c w w' g) (hvw : ∀ (k : Fin a.length ⊕ Fin 1) s
      (k' : Fin ((b ++ [y]) ++ e).length ⊕ Fin R.boundary.1.numOpen) s',
        endMarks v v' k s = endMarks w w' k' s' →
          ∃ t, v' 0 t = endMarks v v' k s ∧ w b.length t = endMarks v v' k s) :
    IsPolygonChain c (betweenMarks b.length a.length v w) w' (between b f e ≫ g) :=
  between_comp_of (Q := fun w g => IsPolygonChain c w w' g) (fun e hg h => hg.strips_comp e h)
    (fun hg h => fed (Z := sequence (b ++ e)) hf ha ha' rfl hg h) hg hvw

end IsPolygonChain

end Ring

/-- **Cells on polygons**: the chain of a cell of filling systems on a polygon is the chain of a
cell on each thick polygon with the same order of boundaries. -/
theorem IsPolygonChain.exists_isCell {K : Type u} [Field K] {d : ℤ}
    {X Y : ChainCategory (fillingFlags (orientationTheory L)) K d} [PartialOrder P]
    {c : (ofSSet (nerve (ULift.{u} P))).Chains K 0} {v w : ℕ → Bool → V} {f : X ⟶ Y}
    (hf : IsPolygonChain c v w f) {S : SurfaceFamily X.boundary.1 Y.boundary.1 0} (hS : S.IsThick)
    (hv : S.IsPolygon (endMarks v w))
    (hvw : ∀ e : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen,
      ∃ e' : Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen,
        endMarks v w e e.isRight = endMarks v w e' e'.isLeft) (o : (orientationTheory L).Or S)
    {dim : ULift.{u} P → ℕ} (hdim : HasSphericalLinks K dim) {k : P} (hc : IsCell dim ⟨k⟩ c) :
    ∃ (A : S.Fillings) (c' : (ofSSet (nerve (ULift.{u} S.Fillings))).Chains K 0),
      f = (S.allFillings o).chains K d c' ∧
        ∀ dim, HasSphericalLinks K dim → IsCell dim ⟨A⟩ c' := by
  have hT := isSmooth_orientationTheory L
  obtain ⟨hX, x, hx, hx', rfl⟩ := hf
  obtain ⟨z, hz, h⟩ := exists_joined_isThick hT x
  rw [FlaggedFamily.isPolygon_iff_of_joined h] at hx
  rw [FlaggedFamily.isUpper_iff_of_joined h] at hx'
  have := hx.simplyConnectedSpace
  have := hv.simplyConnectedSpace
  have : Nonempty (Fin X.boundary.1.numOpen ⊕ Fin Y.boundary.1.numOpen) := ⟨.inl ⟨0, by omega⟩⟩
  obtain ⟨φ, hφ⟩ := hz.exists_isSmoothIso hS (hx.next_eq_of_marks hv hvw)
  obtain ⟨b, hb⟩ := hT.exists_carries hφ z.orientation
  obtain ⟨l, rfl⟩ := exists_eq_ite hT b o
  let θ : P →o S.Fillings := ⟨fun k => hφ.fillings ⟨z.flag k, z.isFilling_flag k⟩,
    fun k l hkl => hφ.fillings.monotone (z.monotone_flag hkl)⟩
  refine ⟨θ k, (((d * l).negOnePow : ℤ) : K) •
    (homOfSSet (nerveMap (OrderHom.uliftMap θ).monotone.functor)).mapChains K 0 c, ?_,
      fun dim' hdim' => (hc.mapChains hdim hdim' (f := θ)
        (fun k l hkl => hx'.le_of_subset (hφ.fillings.le_iff_le.1 hkl)) ?_).smul
          ((d * l).negOnePow.isUnit.map (Int.castRingHom K)).ne_zero⟩
  · rw [x.chains_eq K d h, map_smul, ← chains_allFillings_ite]
    exact hφ.chains_eq_allFillings hT hb θ (fun _ => rfl) K d c
  · rintro _ B hB ⟨k, rfl⟩
    obtain ⟨A, rfl⟩ := hφ.fillings.surjective B
    obtain ⟨l, hl⟩ := hx'.exists_flag_eq A.2 (hφ.fillings.le_iff_le.1 hB)
    exact ⟨l, congrArg hφ.fillings (Subtype.ext hl)⟩

end Universal

end StatementNotions.OpenModuli
