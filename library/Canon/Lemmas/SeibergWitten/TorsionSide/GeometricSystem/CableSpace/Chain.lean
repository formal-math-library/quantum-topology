/-
Centred chains of gluings from a link to a cable of it.
-/
import Canon.Lemmas.Kirby.BraidExterior.Diffeomorph
import Canon.Lemmas.Kirby.BraidExterior.ExteriorPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.CentredSurgery
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableSpace.Peel
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Shear

/-!
# The bands of a cable

In the 3-sphere the complement of a cable of a link is reached from that of the link by gluing
one two-holed cable space after another.  A class with the numbers of copies on the meridians
goes to the class one on every meridian, and on each space it is worth the value on the parallel
on the fibre.  So where gluings with a pair of pants times a circle can be decorated and those
spaces have their centred values, there is a centred chain of gluings with these exponents.

## Main results

* `SeibergWitten.TorsionSide.exists_cablePath`: the chain.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Metric Knot SingularHomology GroupRing AddMonoidAlgebra
open Manifold3.EightResolution (torusAxisFst torusAxisSnd)

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
private abbrev o3 : Manifold.Orientation (𝓡 3) S3 := Manifold.sphereOrientation 3

/-- The class of a turn on the torus of an end of a link complement. -/
private def endTurn {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) (γ : C(Circle, Torus))
    (k : Fin n) : (linkPiece T o3).H :=
  (linkPiece T o3).classMap (integralH1.map ((linkPiece T o3).torus k)
    (integralH1.map γ integralH1.circleGenerator))

/-- The class of a turn on the torus of an end of a two-holed cable space. -/
private def cableTurn {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) (x : Fin n) (ρ : EndProfile)
    (γ : C(Circle, Torus))
    (e : Fin ((TorusTubes.ofTube T o3).cableSpace x ρ PlanePattern.pants).numEnds) :
    ((TorusTubes.ofTube T o3).cableSpace x ρ PlanePattern.pants).H :=
  ((TorusTubes.ofTube T o3).cableSpace x ρ PlanePattern.pants).classMap
    (integralH1.map (((TorusTubes.ofTube T o3).cableSpace x ρ PlanePattern.pants).torus e)
      (integralH1.map γ integralH1.circleGenerator))

/-- The turn around a component is its meridian. -/
private theorem pieceMeridian_eq_endTurn {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L) (k : Fin n) :
    T.pieceMeridian k = endTurn T torusAxisSnd k := by
  rw [T.pieceMeridian_eq]
  rfl

/-- An identification with the pair of pants in other coordinates of no end. -/
private def reparamMatching {P : TorusManifold} (F : EndMatching P Pants.piece) :
    EndMatching (P.reparam fun _ => Diffeomorph.refl _ Torus ∞) Pants.piece where
  diffeo := F.diffeo
  preserves := F.preserves
  ends := F.ends
  torusMap := F.torusMap
  diffeo_torusEnd i q s hs := F.diffeo_torusEnd i q s hs

/-- A piece matched with the pair of pants is path connected. -/
private theorem pathConnectedSpace_of_matching {P : TorusManifold}
    (F : EndMatching P Pants.piece) : PathConnectedSpace P.carrier :=
  F.diffeo.symm.surjective.pathConnectedSpace F.diffeo.symm.continuous

/-- A stage of the cabling: parallels inside the solid tori with the weights left on them, and
the chain which leads there. -/
private structure Stage {K : Comparison} (J : Valuation (geometricSystem K))
    (Z : Centring (geometricSystem K)) {n : ℕ} {L : Link (𝓡 3) S3 n} (T : Tube L)
    (a : Fin n → ℕ) (l : Fin n → ℤ) {E : TorusManifold} (b₀ : K.Base E) (c₀ : E.H →+ ℤ)
    (ks : List ℤ) where
  /-- The number of parallels. -/
  size : ℕ
  /-- The parallels. -/
  family : Tube.PlugFamily n size
  real : ∀ k (t : ℝ), (family.plug k (t : ℂ)).im = 0
  /-- The weights. -/
  weight : Fin size → ℕ
  one_le : ∀ k, 1 ≤ weight k
  sum_weight : ∀ i, ∑ k ∈ Finset.univ.filter (fun k => family.idx k = i), weight k = a i
  /-- The coordinates of the tori. -/
  coords : Fin size → TorusDiffeomorph
  linear : ∀ k x y, coords k (x * y) = coords k x * coords k y
  /-- The decoration. -/
  base : K.Base ((linkPiece (T.plugTube family) o3).reparam coords)
  /-- The class. -/
  cls : (linkPiece (T.plugTube family) o3).H →+ ℤ
  cls_meridian : ∀ k, cls (endTurn (T.plugTube family) torusAxisSnd k) = weight k
  cls_parallel : ∀ k, cls (endTurn (T.plugTube family) torusAxisFst k) = l (family.idx k)
  /-- The chain. -/
  path : CablePath J (K.piece E b₀) c₀
    (K.piece ((linkPiece (T.plugTube family) o3).reparam coords) base) cls ks
  centred : path.IsCentred Z

/-- An identification with the pair of pants makes the classes which do not vanish on the fibre
admissible. -/
private theorem isAdmissible_of_matching {P : TorusManifold} (F : EndMatching P Pants.piece)
    {φ : P.H →+ ℤ} (h : φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0) :
    P.IsAdmissible φ := by
  have h' := (F.isAdmissible_comp_iff (φ.comp F.homologyEquiv.symm.toAddMonoidHom)).2
    (Pants.isAdmissible_of_ne_zero _ (Or.inr h) (Or.inr h) (Or.inr h))
  have e : (φ.comp F.homologyEquiv.symm.toAddMonoidHom).comp (TorusManifold.mapH F.map) = φ :=
    AddMonoidHom.ext fun y => congrArg φ (F.homologyEquiv.symm_apply_apply y)
  exact e ▸ h'

/-- The 3-sphere is path connected. -/
private theorem pathConnectedSpace_sphere : PathConnectedSpace S3 :=
  isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast Nat.one_lt_ofNat) _ zero_le_one)

/-- A chain of no gluing is centred. -/
private theorem isCentred_refl {K : Comparison} {J : Valuation (geometricSystem K)}
    {Z : Centring (geometricSystem K)} (M : (geometricSystem K).Piece)
    (c : (geometricSystem K).H M →+ ℤ) : (CablePath.refl (J := J) M c).IsCentred Z := by
  simp [CablePath.IsCentred]

/-- A centred chain with one more centred band is centred. -/
private theorem isCentred_snoc {K : Comparison} {J : Valuation (geometricSystem K)}
    {Z : Centring (geometricSystem K)} {E M P N : (geometricSystem K).Piece}
    {cE : (geometricSystem K).H E →+ ℤ} {cN : (geometricSystem K).H N →+ ℤ} {m k : List ℤ}
    {f : (geometricSystem K).Gluing M P N}
    {p : CablePath J E cE M (cN.comp ((geometricSystem K).incl₁ f)) m}
    {hP : (geometricSystem K).IsAdmissible P (cN.comp ((geometricSystem K).incl₂ f))}
    {b : ℤ} {ε : ℤˣ}
    {hb : J.valueAlong P (cN.comp ((geometricSystem K).incl₂ f)) =
      ⇑(single b (ε : ℤ) * listDenominator k : AddMonoidAlgebra ℤ ℤ).coeff}
    (hp : p.IsCentred Z)
    (hc : Z.centre P (cN.comp ((geometricSystem K).incl₂ f)) + (2 * b + k.sum) = 0) :
    (CablePath.snoc f p hP b ε hb).IsCentred Z := by
  rw [CablePath.IsCentred]
  exact ⟨hp, hc⟩

/-- The weights after one unit has gone from the place `x` to a new last one. -/
private def peelWeight {m : ℕ} (w : Fin m → ℕ) (x : Fin m) : Fin (m + 1) → ℕ :=
  Fin.snoc (fun k => if k = x then w x - 1 else w k) 1

/-- Peeling moves no weight to another component. -/
private theorem sum_peelWeight {n m : ℕ} (P : Tube.PlugFamily n m) (w : Fin m → ℕ) (x : Fin m)
    (hx : 1 ≤ w x) (j : Fin n) :
    ∑ k ∈ Finset.univ.filter (fun k => (P.comp (Tube.PlugFamily.peel x)).idx k = j),
        peelWeight w x k = ∑ k ∈ Finset.univ.filter (fun k => P.idx k = j), w k := by
  rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
  simp only [Tube.PlugFamily.comp, Tube.PlugFamily.peel_idx_castSucc,
    Tube.PlugFamily.peel_idx_last, peelWeight, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ (fun k => if P.idx k = j then w k else 0) (Finset.mem_univ x),
    Finset.sum_congr rfl fun k hk => by rw [if_neg (Finset.ne_of_mem_erase hk)]]
  rw [if_pos rfl]
  split_ifs <;> omega

/-- Peeling adds one parallel over its component. -/
private theorem card_peel {n m : ℕ} (P : Tube.PlugFamily n m) (x : Fin m) (j : Fin n) :
    (Finset.univ.filter fun k => (P.comp (Tube.PlugFamily.peel x)).idx k = j).card =
      (Finset.univ.filter fun k => P.idx k = j).card + if P.idx x = j then 1 else 0 := by
  rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
  simp only [Tube.PlugFamily.comp, Tube.PlugFamily.peel_idx_castSucc,
    Tube.PlugFamily.peel_idx_last]

/-- A band worth `t ^ (σ l) - 1` is one worth `t ^ l - 1`, centred with it. -/
private theorem exists_band_neg {e l : ℤ} {ε : ℤˣ} {C : ℤ} (σ : ℤˣ)
    (hC : C + (2 * e + σ * l) = 0) :
    ∃ (b : ℤ) (η : ℤˣ), C + (2 * b + [l].sum) = 0 ∧
      (single e (ε : ℤ) * (single ((σ : ℤ) * l) 1 - 1) : AddMonoidAlgebra ℤ ℤ) =
        single b (η : ℤ) * listDenominator [l] := by
  have hl : (listDenominator [l] : AddMonoidAlgebra ℤ ℤ) = single l 1 - 1 := by
    simp [listDenominator]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simp only [Units.val_one, one_mul, List.sum_singleton] at *
    exact ⟨e, ε, hC, by rw [hl]⟩
  · simp only [Units.val_neg, Units.val_one, neg_mul, one_mul, List.sum_singleton] at *
    refine ⟨e - l, -ε, by linarith, ?_⟩
    rw [hl, mul_sub, mul_sub, single_mul_single, single_mul_single, mul_one, mul_one, mul_one,
      mul_one, Units.val_neg, single_neg, single_neg, sub_add_cancel, sub_neg_eq_add,
      sub_eq_add_neg e l]
    abel

/-- **The class across a peeling**: the class with the new weights restricts to the old one, is
worth the parallel, up to a sign, on the fibre of the cable space and the same on the new
parallels. -/
private theorem exists_peelClass {m : ℕ} {L₁ : Link (𝓡 3) S3 m} (T₁ : Tube L₁) (x : Fin m)
    (ρ : EndProfile) (w : Fin m → ℕ) (c : (linkPiece T₁ o3).H →+ ℤ)
    (hcm : ∀ k, c (endTurn T₁ torusAxisSnd k) = w k) (hx : 1 ≤ w x) {v : ℤ}
    (hv : c (endTurn T₁ torusAxisFst x) = v) :
    ∃ (F₀ : EndMatching ((TorusTubes.ofTube T₁ o3).cableSpace x ρ PlanePattern.pants) Pants.piece)
      (σ : ℤˣ) (c' : (linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).H →+ ℤ),
      (∃ ε, F₀.torusMap = TorusTubes.pantsTorusMap ε) ∧
      c'.comp ((Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
        (Drilling.linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3)).inclH₁ = c ∧
      c'.comp ((Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
        (Drilling.linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3)).inclH₂
          (F₀.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) = (σ : ℤ) * v ∧
      (∀ k, c' (endTurn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisSnd k) =
        peelWeight w x k) ∧
      c' (endTurn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisFst (Fin.last m)) = v ∧
      ∀ y, c' (endTurn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisFst y.castSucc) =
        c (endTurn T₁ torusAxisFst y) := by
  let T₂ := T₁.plugTube (Tube.PlugFamily.peel x)
  let Sp := Splitting.peel T₁ o3 x
  let d := Drilling.linkPiece T₁ o3
  let d' := Drilling.linkPiece T₂ o3
  let G := Sp.gluing ρ d d'
  obtain ⟨F₀, σ, hF₀, hfib, hmer⟩ :=
    (TorusTubes.ofTube T₁ o3).exists_endMatching_pants_classes x ρ
  obtain ⟨c', hc', -⟩ := T₂.existsUnique_hom_pieceMeridian fun k => (peelWeight w x k : ℤ)
  have hc'm : ∀ k, c' (endTurn T₂ torusAxisSnd k) = peelWeight w x k := fun k =>
    (congrArg c' (pieceMeridian_eq_endTurn T₂ k)).symm.trans (hc' k)
  have hold : ∀ γ (y : Fin m), y ≠ x →
      G.inclH₁ (endTurn T₁ γ y) = endTurn T₂ γ y.castSucc := fun γ y hy =>
    Sp.inclH₁_of_ne ρ d d' γ y.castSucc ⟨y, hy⟩ (by simp [Sp, Splitting.peel,
      Splitting.peelEquiv, hy])
  have hin₀ : ∀ γ, G.inclH₂ (cableTurn T₁ x ρ γ (finSumFinEquiv (Sum.inl 0))) =
      endTurn T₂ γ x.castSucc := fun γ =>
    Sp.inclH₂_inner ρ d d' γ x.castSucc 0 (by simp [Sp, Splitting.peel, Splitting.peelEquiv])
  have hin₁ : ∀ γ, G.inclH₂ (cableTurn T₁ x ρ γ (finSumFinEquiv (Sum.inl 1))) =
      endTurn T₂ γ (Fin.last m) := fun γ =>
    Sp.inclH₂_inner ρ d d' γ (Fin.last m) 1 (by simp [Sp, Splitting.peel, Splitting.peelEquiv])
  have hself : ∀ γ, G.inclH₁ (endTurn T₁ γ x) = G.inclH₂ (cableTurn T₁ x ρ γ
      ((TorusTubes.ofTube T₁ o3).outerEnd x ρ PlanePattern.pants)) := fun γ =>
    Sp.inclH₁_self ρ d d' γ
  have hcomp : c'.comp G.inclH₁ = c := by
    refine (T₁.existsUnique_hom_pieceMeridian fun k => (w k : ℤ)).unique (fun k => ?_)
      fun k => (congrArg c (pieceMeridian_eq_endTurn T₁ k)).trans (hcm k)
    rw [AddMonoidHom.comp_apply, pieceMeridian_eq_endTurn]
    by_cases hk : k = x
    · rw [hk, hself, show cableTurn T₁ x ρ torusAxisSnd _ =
          cableTurn T₁ x ρ torusAxisSnd (finSumFinEquiv (Sum.inl 0)) +
            cableTurn T₁ x ρ torusAxisSnd (finSumFinEquiv (Sum.inl 1)) from hmer,
        map_add, map_add, hin₀, hin₁, hc'm, hc'm]
      simp only [peelWeight, Fin.snoc_castSucc, Fin.snoc_last, if_pos]
      push_cast [Nat.cast_sub hx]
      omega
    · rw [hold _ _ hk, hc'm]
      simp [peelWeight, hk]
  set fib := F₀.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)) with hfibdef
  have hpar : c' (G.inclH₂ ((σ : ℤ) • fib)) = v := by
    rw [← hfib ((TorusTubes.ofTube T₁ o3).outerEnd x ρ PlanePattern.pants),
      ← hv, ← hcomp]
    exact congrArg c' (hself _).symm
  have hfibl : (c'.comp G.inclH₂) fib = (σ : ℤ) * v := by
    rw [map_zsmul, map_zsmul, smul_eq_mul] at hpar
    rw [← hpar, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
    rfl
  refine ⟨F₀, σ, c', hF₀, hcomp, hfibl, hc'm, ?_, fun y => ?_⟩
  · exact (congrArg c' (hin₁ _)).symm.trans
      ((congrArg (fun z => c' (G.inclH₂ z)) (hfib _)).trans hpar)
  · by_cases hy : y = x
    · subst hy
      exact (congrArg c' (hin₀ _)).symm.trans
        ((congrArg (fun z => c' (G.inclH₂ z)) (hfib _)).trans (hpar.trans hv.symm))
    · rw [← hold _ _ hy, ← AddMonoidHom.comp_apply, hcomp]

variable {K : Comparison} {J : Valuation (geometricSystem K)} {Z : Centring (geometricSystem K)}
  {n : ℕ} {L : Link (𝓡 3) S3 n} {T : Tube L} {a : Fin n → ℕ} {l : Fin n → ℤ}
  {E : TorusManifold} {b₀ : K.Base E} {c₀ : E.H →+ ℤ}
  (hglue : ∀ {E P M : TorusManifold} [PathConnectedSpace P.carrier]
    [PathConnectedSpace M.carrier] (f : TorusGluing E P M), f.numSeams = 1 → f.IsLinear →
      ∀ F : EndMatching P Pants.piece, (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) →
      ∀ b : K.Base E, ∃ (b₂ : K.Base P) (bM : K.Base M) (s : M.H) (σ : ℤˣ),
        K.IsGlueComparison b b₂ bM f s σ)
  (hpants : ∀ (P : TorusManifold) (F : EndMatching P Pants.piece),
    (∃ ε, F.torusMap = TorusTubes.pantsTorusMap ε) → ∀ (b : K.Base P) (φ : P.H →+ ℤ),
      φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 →
      ∃ (e : ℤ) (ε : ℤˣ), J.valueAlong (K.piece P b) φ =
        ⇑(single e (ε : ℤ) *
          (single (φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) 1 - 1) :
          AddMonoidAlgebra ℤ ℤ).coeff ∧
        Z.centre (K.piece P b) φ +
          (2 * e + φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1)))) = 0)
  (hl : ∀ i, l i ≠ 0) {ks : List ℤ}

include hglue hpants in
/-- **One band**: a component of weight `w x` and non-zero value `v` on the parallel is split
into two, of weights `w x - 1` and one, with the same value on their parallels, by a centred band
with exponent `v`. -/
private theorem exists_band {m : ℕ} {L₁ : Link (𝓡 3) S3 m} (T₁ : Tube L₁) (w : Fin m → ℕ)
    (ψ : Fin m → TorusDiffeomorph) (hψ : ∀ k y z, ψ k (y * z) = ψ k y * ψ k z)
    (b : K.Base ((linkPiece T₁ o3).reparam ψ)) (c : (linkPiece T₁ o3).H →+ ℤ)
    (hcm : ∀ k, c (endTurn T₁ torusAxisSnd k) = w k) (x : Fin m) (hx : 1 ≤ w x) {v : ℤ}
    (hv : c (endTurn T₁ torusAxisFst x) = v) (hv₀ : v ≠ 0)
    (q₀ : CablePath J (K.piece E b₀) c₀ (K.piece ((linkPiece T₁ o3).reparam ψ) b) c ks)
    (hq₀ : q₀.IsCentred Z) :
    ∃ (ψ' : Fin (m + 1) → TorusDiffeomorph)
      (bM : K.Base ((linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).reparam ψ'))
      (c' : (linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).H →+ ℤ)
      (q : CablePath J (K.piece E b₀) c₀ (K.piece
        ((linkPiece (T₁.plugTube (Tube.PlugFamily.peel x)) o3).reparam ψ') bM) c' (ks ++ [v])),
      q.IsCentred Z ∧ (∀ k y z, ψ' k (y * z) = ψ' k y * ψ' k z) ∧
      (∀ k, c' (endTurn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisSnd k) =
        peelWeight w x k) ∧
      c' (endTurn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisFst (Fin.last m)) = v ∧
      ∀ y, c' (endTurn (T₁.plugTube (Tube.PlugFamily.peel x)) torusAxisFst y.castSucc) =
        c (endTurn T₁ torusAxisFst y) := by
  classical
  obtain ⟨ρ⟩ := EndProfile.nonempty
  obtain ⟨F₀, σ, c', ⟨εF, hεF⟩, hcomp, hfibl, hm', hlast, hold⟩ :=
    exists_peelClass T₁ x ρ w c hcm hx hv
  let T₂ := T₁.plugTube (Tube.PlugFamily.peel x)
  let G := (Splitting.peel T₁ o3 x).gluing ρ (Drilling.linkPiece T₁ o3)
    (Drilling.linkPiece T₂ o3)
  let C := (TorusTubes.ofTube T₁ o3).cableSpace x ρ PlanePattern.pants
  let ψ₂ : Fin C.numEnds → TorusDiffeomorph := fun _ => Diffeomorph.refl _ Torus ∞
  let ψ' : Fin (m + 1) → TorusDiffeomorph := G.glueCoordinates ψ ψ₂
  have hψ' : ∀ k y z, ψ' k (y * z) = ψ' k y * ψ' k z := by
    intro k y z
    show G.glueCoordinates ψ ψ₂ k (y * z) =
      G.glueCoordinates ψ ψ₂ k y * G.glueCoordinates ψ ψ₂ k z
    simp only [TorusGluing.glueCoordinates]
    rcases G.endEquiv.symm k with e | e
    exacts [hψ _ y z, rfl]
  let F : EndMatching (C.reparam ψ₂) Pants.piece := reparamMatching F₀
  have := pathConnectedSpace_sphere
  have : PathConnectedSpace (C.reparam ψ₂).carrier := pathConnectedSpace_of_matching F
  have : PathConnectedSpace ((linkPiece T₂ o3).reparam ψ').carrier :=
    pathConnectedSpace_linkPiece T₂ o3
  obtain ⟨b₂, bM, s, σG, hG⟩ := hglue (G.reparam ψ ψ₂) rfl
    (fun k y z => hψ _ y z) F ⟨εF, hεF⟩ b
  let φ : (C.reparam ψ₂).H →+ ℤ := c'.comp G.inclH₂
  have hfibl' : φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) = (σ : ℤ) * v :=
    hfibl
  have hφ : φ (F.homologyEquiv.symm (Pants.homologyEquiv.symm (0, 0, 1))) ≠ 0 := by
    rw [hfibl']
    exact mul_ne_zero σ.ne_zero hv₀
  obtain ⟨e, ε, hval, hcen⟩ := hpants _ F ⟨εF, hεF⟩ b₂ φ hφ
  rw [hfibl'] at hcen hval
  obtain ⟨bb, η, hbc, hband⟩ := exists_band_neg σ (ε := ε) hcen
  rw [hband] at hval
  -- the new chain
  let f : (geometricSystem K).Gluing (K.piece ((linkPiece T₁ o3).reparam ψ) b)
      (K.piece (C.reparam ψ₂) b₂) (K.piece ((linkPiece T₂ o3).reparam ψ') bM) :=
    ⟨G.reparam ψ ψ₂, s, σG, hG⟩
  obtain ⟨q, hq⟩ : ∃ q : CablePath J (K.piece E b₀) c₀
      (K.piece ((linkPiece T₁ o3).reparam ψ) b) (c'.comp G.inclH₁) ks, q.IsCentred Z :=
    hcomp.symm ▸ ⟨q₀, hq₀⟩
  exact ⟨ψ', bM, c', CablePath.snoc f q (isAdmissible_of_matching F hφ) bb η hval,
    isCentred_snoc hq hbc, hψ', hm', hlast, hold⟩

include hglue hpants hl in
/-- One more parallel over a component which has fewer than asked for. -/
private theorem Stage.exists_succ (S : Stage J Z T a l b₀ c₀ ks) (i : Fin n)
    (hi : (Finset.univ.filter fun k => S.family.idx k = i).card < a i) :
    ∃ S' : Stage J Z T a l b₀ c₀ (ks ++ [l i]), ∀ j,
      (Finset.univ.filter fun k => S'.family.idx k = j).card =
        (Finset.univ.filter fun k => S.family.idx k = j).card + if i = j then 1 else 0 := by
  classical
  obtain ⟨m, P, hreal, w, hw, hsum, ψ, hψ, b, c, hcm, hcp, q₀, hq₀⟩ := S
  obtain ⟨x, rfl, hwx⟩ : ∃ x, P.idx x = i ∧ 2 ≤ w x := by
    by_contra h
    push Not at h
    refine hi.ne ?_
    rw [← hsum i, Finset.card_eq_sum_ones]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h₁ := h k (Finset.mem_filter.1 hk).2
    have h₂ := hw k
    omega
  obtain ⟨ψ', bM, c', q, hq, hψ', hm', hlast, hold⟩ := exists_band hglue hpants (T.plugTube P) w ψ
    hψ b c hcm x (hw x) (hcp x) (hl _) q₀ hq₀
  refine ⟨⟨m + 1, P.comp (Tube.PlugFamily.peel x), fun k t => ?_, peelWeight w x, ?_,
    fun j => (sum_peelWeight P w x (hw x) j).trans (hsum j), ψ', hψ', bM, c', hm', ?_, q, hq⟩,
    fun j => card_peel P x j⟩
  · show (P.plug _ ((Tube.PlugFamily.peel x).plug k (t : ℂ))).im = 0
    obtain ⟨u, hu⟩ : ∃ u : ℝ, (Tube.PlugFamily.peel x).plug k (t : ℂ) = (u : ℂ) :=
      ⟨((Tube.PlugFamily.peel x).plug k (t : ℂ)).re, Complex.ext (by simp)
        (by simp [Tube.PlugFamily.peel_plug_ofReal_im])⟩
    rw [hu]
    exact hreal _ u
  · refine Fin.lastCases ?_ fun k => ?_ <;> simp only [peelWeight, Fin.snoc_castSucc, Fin.snoc_last]
    · exact le_rfl
    split_ifs
    exacts [by omega, hw k]
  · refine Fin.lastCases ?_ fun y => ?_
    · refine hlast.trans (congrArg l ?_)
      exact (congrArg P.idx (Tube.PlugFamily.peel_idx_last x)).symm
    · refine (hold y).trans ((hcp y).trans (congrArg l ?_))
      exact (congrArg P.idx (Tube.PlugFamily.peel_idx_castSucc x y)).symm

include hglue hpants hl in
/-- The parallels still to be split off are split off one by one. -/
private theorem Stage.exists_finish : ∀ (todo : List (Fin n)) (ks : List ℤ)
    (S : Stage J Z T a l b₀ c₀ ks),
    (∀ i, (Finset.univ.filter fun k => S.family.idx k = i).card + todo.count i = a i) →
    ∃ S' : Stage J Z T a l b₀ c₀ (ks ++ todo.map l),
      ∀ i, (Finset.univ.filter fun k => S'.family.idx k = i).card = a i
  | [], ks, S, h => by
    rw [List.map_nil, List.append_nil]
    exact ⟨S, fun i => by simpa using h i⟩
  | i :: todo, ks, S, h => by
    obtain ⟨S₁, h₁⟩ := S.exists_succ hglue hpants hl i (by
      have := h i
      rw [List.count_cons_self] at this
      omega)
    have h' : ∀ j, (Finset.univ.filter fun k => S₁.family.idx k = j).card + todo.count j =
        a j := fun j => by
      rw [h₁, ← h j, List.count_cons]
      simp only [beq_iff_eq]
      split_ifs <;> omega
    obtain ⟨S₂, h₂⟩ := exists_finish todo (ks ++ [l i]) S₁ h'
    rw [List.map_cons, ← List.singleton_append, ← List.append_assoc]
    exact ⟨S₂, h₂⟩

/-- A link with a tube is that of the planes themselves. -/
private theorem exists_start (φ : Fin n → TorusDiffeomorph)
    (b : K.Base ((linkPiece T o3).reparam φ)) (c : (linkPiece T o3).H →+ ℤ)
    (hcm : ∀ i, c (endTurn T torusAxisSnd i) = a i)
    (hcp : ∀ i, c (endTurn T torusAxisFst i) = l i)
    {L' : Link (𝓡 3) S3 n} (T' : Tube L') (hL : L' = L) (hT : ∀ i p, T' i p = T i p) :
    ∃ (b' : K.Base ((linkPiece T' o3).reparam φ)) (c' : (linkPiece T' o3).H →+ ℤ),
      (∀ i, c' (endTurn T' torusAxisSnd i) = a i) ∧
      (∀ i, c' (endTurn T' torusAxisFst i) = l i) ∧
      ∃ q : CablePath J (K.piece ((linkPiece T o3).reparam φ) b) c
        (K.piece ((linkPiece T' o3).reparam φ) b') c' [], q.IsCentred Z := by
  subst hL
  obtain rfl : T' = T := by
    cases T'
    cases T
    congr
    exact funext fun i => funext (hT i)
  exact ⟨b, c, hcm, hcp, CablePath.refl _ _, isCentred_refl _ _⟩

/-- When every component has all its parallels the stage is a cable. -/
private theorem Stage.exists_cable (S : Stage J Z T a l b₀ c₀ ks)
    (hcard : ∀ i, (Finset.univ.filter fun k => S.family.idx k = i).card = a i)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (L' : Link (𝓡 3) S3 (∑ i, a i)) (U : Tube L') (ψ : Fin (∑ i, a i) → TorusDiffeomorph)
      (b' : K.Base ((linkPiece U o3).reparam ψ)) (c' : (linkPiece U o3).H →+ ℤ)
      (q : CablePath J (K.piece E b₀) c₀ (K.piece ((linkPiece U o3).reparam ψ) b') c' ks),
      q.IsCentred Z ∧ U.SameExterior (T.cableTube a) ∧ (∀ i, c' (U.pieceMeridian i) = 1) ∧
        ∀ i x y, ψ i (x * y) = ψ i x * ψ i y := by
  classical
  obtain ⟨m, P, hreal, w, hw, hsum, ψ, hψ, b', c', hcm', hcp', q, hq⟩ := S
  dsimp only at hcard
  obtain rfl : m = ∑ i, a i := by
    rw [← Finset.sum_congr rfl fun i _ => hcard i, ← Finset.card_eq_sum_card_fiberwise
      fun k _ => Finset.mem_univ (P.idx k), Finset.card_univ, Fintype.card_fin]
  have hone : ∀ k, w k = 1 := fun k => by
    refine ((Finset.sum_eq_sum_iff_of_le
      (s := Finset.univ.filter fun j => P.idx j = P.idx k) fun j _ => hw j).1 ?_ k
      (Finset.mem_filter.2 ⟨Finset.mem_univ k, rfl⟩)).symm
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, hcard]
  refine ⟨_, T.plugTube P, ψ, b', c', q, hq,
    Tube.sameExterior_of_equivalent _ _ (Tube.PlugFamily.preservesOrientation T P hT)
      (hT.cableTube a) (Tube.PlugFamily.equivalent_cableLink T a P
        (fun k => by simpa using hreal k 0) fun i => by rw [Fintype.card_subtype, hcard]),
    fun k => ?_, hψ⟩
  rw [pieceMeridian_eq_endTurn, hcm', hone, Nat.cast_one]

/-- The list of the components still to be peeled: each `a i - 1` times. -/
private theorem count_peelList (ha : ∀ i, 1 ≤ a i) (i : Fin n) :
    1 + (List.ofFn fun i => List.replicate (a i - 1) i).flatten.count i = a i := by
  simp [List.count_flatten, List.map_ofFn, List.sum_ofFn, List.count_replicate,
    Function.comp_def, Nat.add_sub_cancel' (ha i)]

include hglue hpants hl in
/-- **The chain of a cable.**  From the complement of a link in the 3-sphere, with a class worth
`a i` on the meridians and `l i` on the parallels, centred bands with exponents `l i`, `a i - 1`
times each, lead to the complement of a link with the exterior of the cable and the class one
on its meridians. -/
theorem exists_cablePath (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (ha : ∀ i, 1 ≤ a i) (φ : Fin n → TorusDiffeomorph)
    (hφ : ∀ i x y, φ i (x * y) = φ i x * φ i y)
    (b : K.Base ((linkPiece T (Manifold.sphereOrientation 3)).reparam φ))
    (c : (linkPiece T (Manifold.sphereOrientation 3)).H →+ ℤ)
    (hcm : ∀ i, c (T.pieceMeridian i) = a i)
    (hcp : ∀ i, c ((linkPiece T (Manifold.sphereOrientation 3)).classMap
      (integralH1.map ((linkPiece T (Manifold.sphereOrientation 3)).torus i)
        (integralH1.map torusAxisFst integralH1.circleGenerator))) = l i) :
    ∃ (L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (∑ i, a i)) (S : Tube L')
      (ψ : Fin (∑ i, a i) → TorusDiffeomorph)
      (b' : K.Base ((linkPiece S (Manifold.sphereOrientation 3)).reparam ψ))
      (c' : (linkPiece S (Manifold.sphereOrientation 3)).H →+ ℤ)
      (q : CablePath J (K.piece ((linkPiece T (Manifold.sphereOrientation 3)).reparam φ) b) c
        (K.piece ((linkPiece S (Manifold.sphereOrientation 3)).reparam ψ) b') c'
        (List.ofFn fun i => List.replicate (a i - 1) (l i)).flatten),
      q.IsCentred Z ∧ S.SameExterior (T.cableTube a) ∧ (∀ i, c' (S.pieceMeridian i) = 1) ∧
        ∀ i x y, ψ i (x * y) = ψ i x * ψ i y := by
  classical
  obtain ⟨b₁, c₁, hm₁, hp₁, q₁, hq₁⟩ := exists_start (J := J) (Z := Z) φ b c
    (fun i => (congrArg c (pieceMeridian_eq_endTurn T i)).symm.trans (hcm i)) hcp
    (T.plugTube (Tube.PlugFamily.id n))
    (Link.ext fun i t => T.core i t) fun i p => rfl
  let S₀ : Stage J Z T a l b c [] :=
    { size := n
      family := Tube.PlugFamily.id n
      real := fun k t => Complex.ofReal_im t
      weight := a
      one_le := ha
      sum_weight := fun i => by
        refine Finset.sum_eq_single_of_mem i (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩) ?_
        exact fun k hk hne => absurd (Finset.mem_filter.1 hk).2 hne
      coords := φ
      linear := hφ
      base := b₁
      cls := c₁
      cls_meridian := hm₁
      cls_parallel := hp₁
      path := q₁
      centred := hq₁ }
  obtain ⟨S', hcard⟩ := Stage.exists_finish hglue hpants hl
    (List.ofFn fun i => List.replicate (a i - 1) i).flatten [] S₀ fun i => by
      rw [show (Finset.univ.filter fun k => S₀.family.idx k = i) = {i} by
        ext k
        exact ⟨fun h => Finset.mem_singleton.2 (Finset.mem_filter.1 h).2,
          fun h => Finset.mem_filter.2 ⟨Finset.mem_univ k, Finset.mem_singleton.1 h⟩⟩,
        Finset.card_singleton, count_peelList ha i]
  obtain ⟨L', U, ψ, b', c', q, hq, hU, hm, hψ⟩ := S'.exists_cable hcard hT
  have hlist : [] ++ (List.ofFn fun i => List.replicate (a i - 1) i).flatten.map l =
      (List.ofFn fun i => List.replicate (a i - 1) (l i)).flatten := by
    simp [List.map_flatten, List.map_ofFn, Function.comp_def, List.map_replicate]
  rw [← hlist]
  exact ⟨L', U, ψ, b', c', q, hq, hU, hm, hψ⟩

end SeibergWitten.TorsionSide

end
