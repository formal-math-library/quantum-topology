/-
The loops of the boundary of the colour cover over a square.
-/
import Canon.Lemmas.Manifold3.ColourCover.Dichotomy

/-!
# The loops over a square

Over a square the boundary of the colour cover is a torus of four squares.  The lift to the
chambers of a middle line of the square, doubled at the two discs at its ends, joins the middle of
the square to its translate by the product of the two reflections.  So the translations of a
square of lifted discs are values of loops of the boundary.

## Main results

* `Manifold3.ColourPattern.exists_boundary_loop`: a doubled line;
* `Manifold3.ColourPattern.hasSquareLoops`.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

noncomputable section

open Set Topology TopManifold CoxeterExtension
open FundamentalGroup (map fromPath)
open scoped unitInterval

namespace Manifold3.ColourPattern

variable {N W : Type} [TopologicalSpace N] [TopologicalSpace W] {P : ColourPattern N} {p : W → N}

/-- A point of a chamber over the rest of the boundary lies over the boundary of the colour
cover. -/
theorem toCover_chamber_mem_boundary (hN : IsTopologicalManifold 3 N)
    (d : (P.faceGraph p).coxeterMatrix.Group) {w : W} (hw : p w ∈ P.rest) :
    P.toCover p (P.chamber p d w) ∈ boundary 3 P.Cover := by
  rw [P.boundary_cover hN]
  exact hw

/-- **A doubled line.** A line over the rest of the boundary from one lifted disc to another of
the same colour gives a loop of the boundary whose value is the product of their reflections. -/
theorem exists_boundary_loop (hN : IsTopologicalManifold 3 N)
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p)) {line : C(I, W)}
    (hline : ∀ t, p (line t) ∈ P.rest) {x y : P.LiftedFace p}
    (hxy : LiftedFace.colour P x = LiftedFace.colour P y) (hx : line 0 ∈ x.1.2)
    (hy : line 1 ∈ y.1.2) (s : I) :
    ∃ u : FundamentalGroup (boundary 3 P.Cover)
        ⟨P.toCover p (P.chamber p 1 (line s)), toCover_chamber_mem_boundary hN 1 (hline s)⟩,
      (hq.deckHom (P.chamber p 1 (line s)) (map (⟨Subtype.val, continuous_subtype_val⟩ :
          C(boundary 3 P.Cover, P.Cover))
        ⟨P.toCover p (P.chamber p 1 (line s)), toCover_chamber_mem_boundary hN 1 (hline s)⟩ u) :
          P.Symmetry p) =
        gen (P.isInvariant_faceGraph p) x * gen (P.isInvariant_faceGraph p) y := by
  let S := (P.faceGraph p).coxeterMatrix.toCoxeterSystem
  have hS : ∀ v, S.simple v * S.simple v = 1 := fun v => S.simple_mul_simple_self v
  let cell : (P.faceGraph p).coxeterMatrix.Group → C(I, P.Chambers p) := fun d =>
    ⟨fun t => P.chamber p d (line t), (MirrorSpace.continuous_cell d).comp line.continuous⟩
  have glue : ∀ d (v : P.LiftedFace p) (t : I), line t ∈ v.1.2 → cell d t = cell (d * S.simple v) t :=
    fun d v t h => (Development.cell_mul_simple d
      (show v ∈ mirrorsAt (P.mirrors p) (line t) from h)).symm
  -- the lift: forth in the first chamber, back in the second, forth in the third
  let h : P.Symmetry p := gen (P.isInvariant_faceGraph p) y * gen (P.isInvariant_faceGraph p) x
  have hh : h ∈ P.Even p := mem_Even_iff.2 fun b => by
    simp [h, gen, SimpleGraph.colourSign, hxy]
    split_ifs <;> rfl
  have hend : cell (S.simple y * S.simple x) s =
      (⟨h, hh⟩ : P.Even p) • P.chamber p 1 (line s) := by
    show P.chamber p _ _ = h • P.chamber p 1 (line s)
    rw [smul_chamber]
    simp [h, gen, S]
  have : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected (nonempty_Icc.2 zero_le_one))
  let Γ : Path (P.chamber p 1 (line s)) ((⟨h, hh⟩ : P.Even p) • P.chamber p 1 (line s)) :=
    (((PathConnectedSpace.somePath s (1 : I)).map (cell 1).continuous).trans
      (((PathConnectedSpace.somePath (1 : I) 0).map (cell (S.simple y)).continuous).cast
        ((glue 1 y 1 hy).trans (by rw [one_mul])) rfl)).trans
      (((PathConnectedSpace.somePath (0 : I) s).map
        (cell (S.simple y * S.simple x)).continuous).cast (glue _ x 0 hx) hend.symm)
  have hsub : range Γ ⊆ P.toCover p ⁻¹' boundary 3 P.Cover := by
      refine (Path.trans_range _ _).trans_subset (union_subset
        ((Path.trans_range _ _).trans_subset (union_subset ?_ ?_)) ?_) <;>
      exact range_subset_iff.2 fun r => toCover_chamber_mem_boundary hN _ (hline _)
  have hΓ : ∀ t, P.toCover p (Γ t) ∈ boundary 3 P.Cover := fun t => hsub (mem_range_self t)
  let l : Path (⟨P.toCover p (P.chamber p 1 (line s)), toCover_chamber_mem_boundary hN 1 (hline s)⟩ :
      boundary 3 P.Cover)
      ⟨P.toCover p (P.chamber p 1 (line s)), toCover_chamber_mem_boundary hN 1 (hline s)⟩ :=
    { toFun := fun t => ⟨P.toCover p (Γ t), hΓ t⟩
      continuous_toFun := (hq.continuous.comp Γ.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (P.toCover p) Γ.source)
      target' := Subtype.ext ((congrArg (P.toCover p) Γ.target).trans (hq.map_smul _)) }
  refine ⟨fromPath (Path.Homotopic.Quotient.mk l), ?_⟩
  have hv := hq.deckHom_mk Γ (l.map continuous_subtype_val) fun t => rfl
  refine (congrArg Subtype.val hv).trans ?_
  have hgen : ∀ v, (gen (P.isInvariant_faceGraph p) v)⁻¹ = gen (P.isInvariant_faceGraph p) v :=
    fun v => inv_eq_of_mul_eq_one_right (by rw [gen, ← map_mul, hS, map_one])
  rw [Subgroup.coe_inv]
  show h⁻¹ = _
  rw [show h = _ * _ from rfl, mul_inv_rev, hgen, hgen]

/-- **The loops over a square.** The translations of the four lifted discs round a lifted square
are values of loops of the boundary at the middle of the square. -/
theorem hasSquareLoops (hN : IsTopologicalManifold 3 N)
    (hq : IsQuotientCoveringMap (P.toCover p) (P.Even p)) {Q : C(I × I, W)}
    (hpQ : Continuous (p ∘ Q)) (hb : range (p ∘ Q) ⊆ boundary 3 N)
    (hs : ∀ s, ((∃ f, P.colour f = true ∧ p (Q s) ∈ P.face f) ↔ s.1 = 0 ∨ s.1 = 1) ∧
      ((∃ f, P.colour f = false ∧ p (Q s) ∈ P.face f) ↔ s.2 = 0 ∨ s.2 = 1))
    {a c v v' : P.LiftedFace p} (ha : P.colour a.1.1 = false) (hc : P.colour c.1.1 = false)
    (hv : P.colour v.1.1 = true) (hv' : P.colour v'.1.1 = true) (haQ : ∀ t, Q (t, 0) ∈ a.1.2)
    (hcQ : ∀ t, Q (t, 1) ∈ c.1.2) (hvQ : ∀ t, Q (0, t) ∈ v.1.2) (hv'Q : ∀ t, Q (1, t) ∈ v'.1.2) :
    P.HasSquareLoops hq a c v v' := by
  -- the square lies over the rest
  have hrest : ∀ z, p (Q z) ∈ P.rest := fun z => by
    have hd : Dense ({z : I × I | z.1 ≠ 0 ∧ z.1 ≠ 1 ∧ z.2 ≠ 0 ∧ z.2 ≠ 1}) := by
      have hI : Dense ({t : I | t ≠ 0 ∧ t ≠ 1}) := Subtype.dense_iff.2 fun t ht => by
        refine closure_mono (s := Ioo (0 : ℝ) 1) ?_ (by rwa [closure_Ioo zero_ne_one])
        exact fun r hr => ⟨⟨r, Ioo_subset_Icc_self hr⟩,
          ⟨fun e => hr.1.ne' (congrArg Subtype.val e), fun e => hr.2.ne (congrArg Subtype.val e)⟩,
          rfl⟩
      exact (hI.prod hI).mono fun z hz => ⟨hz.1.1, hz.1.2, hz.2.1, hz.2.2⟩
    refine closure_mono ?_ ((image_closure_subset_closure_image hpQ)
      (mem_image_of_mem _ (hd z)))
    rintro _ ⟨w, ⟨h0, h1, h2, h3⟩, rfl⟩
    refine ⟨hb (mem_range_self w), ?_⟩
    rintro (h | h)
    · obtain ⟨f, hf, hm⟩ := P.mem_colourSet.1 h
      exact ((hs w).1.1 ⟨f, hf, hm⟩).elim h0 h1
    · obtain ⟨f, hf, hm⟩ := P.mem_colourSet.1 h
      exact ((hs w).2.1 ⟨f, hf, hm⟩).elim h2 h3
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  refine ⟨P.chamber p 1 (Q (m, m)), toCover_chamber_mem_boundary hN 1 (hrest _), fun T hT => ?_⟩
  rcases hT with rfl | rfl
  · exact exists_boundary_loop hN hq (line := Q.comp ⟨fun t => (m, t), by fun_prop⟩)
      (fun t => hrest _) (ha.trans hc.symm) (haQ m) (hcQ m) m
  · exact exists_boundary_loop hN hq (line := Q.comp ⟨fun t => (t, m), by fun_prop⟩)
      (fun t => hrest _) (hv.trans hv'.symm) (hvQ m) (hv'Q m) m

end Manifold3.ColourPattern

end
