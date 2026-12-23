import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Components
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.PathIsoOps

/-!
# Homeomorphisms of surfaces with several components

Two compact spaces in which every point is joined to the boundary and whose paths between boundary
points correspond have corresponding components. So if on each pair of components such a
correspondence comes from a homeomorphism, one homeomorphism of the two spaces gives the whole.

## Main results

* `Canon.BoundaryPathIso.comap`: a correspondence seen from a part of the boundary.
* `Canon.BoundaryPathIso.exists_homeomorph_of_pathComponents`
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)

namespace Canon

variable {A A' F F' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace F]
  [TopologicalSpace F'] {i : C(A, F)} {i' : C(A', F')}

/-- A correspondence of boundary path classes gives one on any corresponding parts of the
boundary. -/
def BoundaryPathIso.comap {b : C(A, A')} (Θ : BoundaryPathIso i i' b) {B B' : Type*}
    [TopologicalSpace B] [TopologicalSpace B'] (r : C(B, A)) (r' : C(B', A')) (b₀ : C(B, B'))
    (h : r'.comp b₀ = b.comp r) : BoundaryPathIso (i.comp r) (i'.comp r') b₀ where
  toEquiv x y := (Θ.toEquiv (r x) (r y)).trans
    { toFun := fun δ => δ.cast (congrArg i' (DFunLike.congr_fun h x))
        (congrArg i' (DFunLike.congr_fun h y))
      invFun := fun δ => δ.cast (congrArg i' (DFunLike.congr_fun h x)).symm
        (congrArg i' (DFunLike.congr_fun h y)).symm
      left_inv := fun δ => by simp
      right_inv := fun δ => by simp }
  map_trans x y z γ δ := by
    have hr : ∀ w, i' (r' (b₀ w)) = i' (b (r w)) := fun w => congrArg i' (DFunLike.congr_fun h w)
    show (Θ.toEquiv (r x) (r z) (γ.trans δ)).cast (hr x) (hr z) =
      ((Θ.toEquiv (r x) (r y) γ).cast (hr x) (hr y)).trans
        ((Θ.toEquiv (r y) (r z) δ).cast (hr y) (hr z))
    rw [Θ.map_trans]
    generalize Θ.toEquiv (r x) (r y) γ = γ'
    generalize Θ.toEquiv (r y) (r z) δ = δ'
    induction γ' using Path.Homotopic.Quotient.ind with | mk c => ?_
    induction δ' using Path.Homotopic.Quotient.ind with | mk d => ?_
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => by simp [Path.trans_apply]))
  map_boundary x y α := by
    induction α using Path.Homotopic.Quotient.ind with | mk c => ?_
    show (Θ.toEquiv (r x) (r y) ((Path.Homotopic.Quotient.mk (c.map r.continuous)).map i)).cast _ _
      = _
    rw [Θ.map_boundary]
    exact congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => (congrArg i' (DFunLike.congr_fun h (c t))).symm))

/-- Points joined by a class correspond to points joined by a class. -/
private theorem joined_iff {b : C(A, A')} (Θ : BoundaryPathIso i i' b) (x y : A) :
    Joined (i x) (i y) ↔ Joined (i' (b x)) (i' (b y)) := by
  refine ⟨fun ⟨p⟩ => ?_, fun ⟨p⟩ => ?_⟩
  · exact Path.Homotopic.Quotient.ind (motive := fun _ => Joined _ _) (fun q => ⟨q⟩)
      (Θ.toEquiv x y (.mk p))
  · exact Path.Homotopic.Quotient.ind (motive := fun _ => Joined _ _) (fun q => ⟨q⟩)
      ((Θ.toEquiv x y).symm (.mk p))

/-- The inclusion of a subset. -/
private def incl {X : Type*} [TopologicalSpace X] (S : Set X) : C(S, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A correspondence of boundary path classes of two compact spaces, in which every point is
joined to the boundary, comes from a homeomorphism if on each pair of components it does. -/
theorem BoundaryPathIso.exists_homeomorph_of_pathComponents [LocallyPathConnectedSpace F]
    [LocallyPathConnectedSpace F'] [CompactSpace F] [T2Space F'] {b : A ≃ₜ A'}
    (Θ : BoundaryPathIso i i' (b : C(A, A'))) (hF : ∀ z, ∃ a, Joined z (i a))
    (hF' : ∀ z, ∃ a, Joined z (i' a))
    (hrig : ∀ (a : A) (b₀ : i ⁻¹' pathComponent (i a) ≃ₜ i' ⁻¹' pathComponent (i' (b a))),
      (∀ x, (b₀ x : A') = b x) →
      ∀ Θ₀ : BoundaryPathIso (i.restrictPreimage (pathComponent (i a)))
          (i'.restrictPreimage (pathComponent (i' (b a)))) (b₀ : C(_, _)),
        ∃ (g : pathComponent (i a) ≃ₜ pathComponent (i' (b a)))
          (hg : ∀ x, g (i.restrictPreimage _ x) = i'.restrictPreimage _ (b₀ x)),
          ∀ x y γ, Θ₀.toEquiv x y γ = quotientHomeomorphEquiv g (hg x) (hg y) γ) :
    ∃ (g : F ≃ₜ F') (hg : ∀ x, g (i x) = i' (b x)),
      ∀ x y γ, Θ.toEquiv x y γ = quotientHomeomorphEquiv g (hg x) (hg y) γ := by
  classical
  let mk : F → _root_.Quotient (pathSetoid F) := _root_.Quotient.mk _
  have hex : ∀ q, ∃ a, mk (i a) = q := fun q => by
    obtain ⟨z, rfl⟩ := _root_.Quotient.exists_rep q
    obtain ⟨a, ha⟩ := hF z
    exact ⟨a, _root_.Quotient.sound ha.symm⟩
  choose rep hrep using hex
  have hmem : ∀ z, z ∈ pathComponent (i (rep (mk z))) := fun z => _root_.Quotient.exact (hrep _)
  have hq : ∀ q z, z ∈ pathComponent (i (rep q)) → q = mk z := fun q z hz =>
    (hrep q).symm.trans (_root_.Quotient.sound hz)
  -- on each pair of components
  have hpiece : ∀ q, ∃ P : pathComponent (i (rep q)) ≃ₜ pathComponent (i' (b (rep q))),
      (∀ x (hx : i x ∈ pathComponent (i (rep q))), (P ⟨i x, hx⟩ : F') = i' (b x)) ∧
      ∀ (x y : A) (hx : i x ∈ pathComponent (i (rep q))) (hy : i y ∈ pathComponent (i (rep q)))
        (γ : Path (⟨i x, hx⟩ : pathComponent (i (rep q))) ⟨i y, hy⟩)
        (δ : Path (i' (b x)) (i' (b y))),
        (∀ t, δ t = (P (γ t) : F')) →
          Θ.toEquiv x y (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val)) = .mk δ := by
    intro q
    set a := rep q
    set C := pathComponent (i a)
    set C' := pathComponent (i' (b a))
    have hbC : ∀ x, i x ∈ C ↔ i' (b x) ∈ C' := fun x => joined_iff Θ a x
    let b₀ : i ⁻¹' C ≃ₜ i' ⁻¹' C' := b.sets (Set.ext fun x => hbC x)
    let Θc := Θ.comap (incl (i ⁻¹' C)) (incl (i' ⁻¹' C')) (b₀ : C(_, _))
      (ContinuousMap.ext fun x => rfl)
    have hcl : IsClopen (range (incl C)) ∧ IsClopen (range (incl C')) := by
      simp [incl, pathComponent_eq_connectedComponent, isClopen_connectedComponent, C, C']
    have hbij := bijective_quotient_map_of_isClopen_range (j := incl C) .subtypeVal hcl.1
    have hbij' := bijective_quotient_map_of_isClopen_range (j := incl C') .subtypeVal hcl.2
    let Θ₀ : BoundaryPathIso (i.restrictPreimage C) (i'.restrictPreimage C') (b₀ : C(_, _)) :=
      BoundaryPathIso.restrict (k := incl C) (k' := incl C') Θc (fun x y => (hbij _ _).1)
        (fun x y => (hbij' _ _).1) fun x y γ =>
          ⟨fun _ => (hbij' _ _).2 _, fun _ => (hbij _ _).2 _⟩
    obtain ⟨P, hP, hPΘ⟩ := hrig a b₀ (fun x => rfl) Θ₀
    refine ⟨P, fun x hx => congrArg Subtype.val (hP ⟨x, hx⟩), fun x y hx hy γ δ hδ => ?_⟩
    have h := congrArg (Path.Homotopic.Quotient.map · (incl C'))
      (hPΘ ⟨x, hx⟩ ⟨y, hy⟩ (.mk γ))
    refine (Eq.trans ?_ h).trans (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => (hδ t).symm)))
    refine Eq.trans ?_ (Equiv.apply_ofInjective_symm (hbij' (i'.restrictPreimage C' (b₀ ⟨x, hx⟩))
      (i'.restrictPreimage C' (b₀ ⟨y, hy⟩))).1 _).symm
    exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  choose P hPb hPΘ using hpiece
  let g : F → F' := fun z => (P (mk z) ⟨z, hmem z⟩).1
  have hg : ∀ q z (hz : z ∈ pathComponent (i (rep q))), g z = (P q ⟨z, hz⟩).1 := fun q z hz => by
    obtain rfl := hq q z hz
    rfl
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z => by
    refine ContinuousOn.continuousAt (continuousOn_iff_continuous_domRestrict.2 ?_)
      ((IsOpen.pathComponent _).mem_nhds (hmem z))
    exact (continuous_subtype_val.comp (P (mk z)).continuous).congr fun w => (hg _ w.1 w.2).symm
  have hgb : Bijective g := by
    refine ⟨fun z w h => ?_, fun y => ?_⟩
    · have h1 : Joined (i' (b (rep (mk z)))) (i' (b (rep (mk w)))) := by
        refine (show Joined _ (g z) from (P (mk z) ⟨z, hmem z⟩).2).trans ?_
        rw [h]
        exact (show Joined _ (g w) from (P (mk w) ⟨w, hmem w⟩).2).symm
      have hw : w ∈ pathComponent (i (rep (mk z))) := ((joined_iff Θ _ _).2 h1).trans (hmem w)
      exact congrArg Subtype.val
        ((P (mk z)).injective (Subtype.ext (h.trans (hg _ w hw))) :
          (⟨z, hmem z⟩ : pathComponent (i (rep (mk z)))) = ⟨w, hw⟩)
    · obtain ⟨a', ha'⟩ := hF' y
      obtain ⟨a, rfl⟩ := b.surjective a'
      have hy : y ∈ pathComponent (i' (b (rep (mk (i a))))) :=
        ((joined_iff Θ _ _).1 (hmem (i a))).trans ha'.symm
      obtain ⟨⟨z, hz⟩, hzy⟩ := (P (mk (i a))).surjective ⟨y, hy⟩
      exact ⟨z, (hg _ z hz).trans (congrArg Subtype.val hzy)⟩
  let G : F ≃ₜ F' := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) hgc
  refine ⟨G, fun x => hPb _ x (hmem (i x)), fun x y γ => ?_⟩
  induction γ using Path.Homotopic.Quotient.ind with | mk c => ?_
  have hc : ∀ t, c t ∈ pathComponent (i (rep (mk (i x)))) := fun t =>
    Joined.trans (hmem (i x)) ⟨(c.truncateOfLE t.2.1).cast (by simp) (by simp)⟩
  let c' : Path (⟨i x, hmem (i x)⟩ : pathComponent (i (rep (mk (i x))))) ⟨i y, c.target ▸ hc 1⟩ :=
    ⟨⟨fun t => ⟨c t, hc t⟩, by fun_prop⟩, Subtype.ext c.source, Subtype.ext c.target⟩
  exact hPΘ _ x y (hmem (i x)) (c.target ▸ hc 1) c'
    ((c.map hgc).cast (hPb _ x (hmem (i x))).symm
      ((hg _ _ (c.target ▸ hc 1)).trans (hPb _ y (c.target ▸ hc 1))).symm)
    fun t => hg _ _ (hc t)

end Canon
