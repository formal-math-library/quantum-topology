/-
A good map of pieces passes to a map with the same images of mirrors and the same pairings.
-/
import Canon.Lemmas.LowDimensionalTopology.BoundarySign.TorusPairing
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.SideTransport
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.MirrorSurface

/-!
# Good maps through the groups of codes

Let the mirror groups of two pieces be identified with two groups with parities.  If two
isomorphisms of these groups send every odd involution to conjugates of one element and give one
pairing to each of those whose even centraliser is a closed surface group, and the second is good
for the question on the pieces, then so is the first.

## Main results

* `LowDimensionalTopology.Refuter.isGoodMap_of_cupPairing`.
-/

open LowDimensionalTopology.ListedGroup LowDimensionalTopology.GraphGroup LowDimensionalTopology.BoundarySign

noncomputable section

namespace LowDimensionalTopology.Refuter

/-- The correction commutes with isomorphisms that keep the parities. -/
theorem map_parityFix {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H)
    (χ : H →* Multiplicative (ZMod 2)) (r g : G) :
    e (parityFix (χ.comp e.toMonoidHom) r g) = parityFix χ (e r) (e g) := by
  unfold parityFix
  rw [apply_ite e, map_one]
  rfl

/-- An isomorphism maps the even centraliser onto that of the image. -/
theorem map_evenCentralizer {G H : Type*} [_root_.Group G] [_root_.Group H] (e : G ≃* H)
    (χ : H →* Multiplicative (ZMod 2)) (r : G) :
    (evenCentralizer (χ.comp e.toMonoidHom) r).map e.toMonoidHom = evenCentralizer χ (e r) := by
  refine Subgroup.ext fun x => ?_
  rw [Subgroup.mem_map, mem_evenCentralizer]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨h1, h2⟩ := mem_evenCentralizer.1 hg
    exact ⟨by simpa only [MulEquiv.coe_toMonoidHom, map_mul] using congrArg e h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm x, mem_evenCentralizer.2 ⟨e.injective ?_, ?_⟩, e.apply_symm_apply x⟩
    · simpa only [map_mul, e.apply_symm_apply] using h1
    · simpa using h2

/-- **A map is good when a good one has the same images of mirrors and the same pairings.** -/
theorem isGoodMap_of_cupPairing {p : (PieceInput × PieceInput) × Bool} {P Q : List (List ℕ)}
    {a a' : ℕ} {A B : Type} [_root_.Group A] [_root_.Group B] (hx : IsPiece p.1.1)
    (hy : IsPiece p.1.2) (ht : treeTest p.1.1.1 a P = true)
    (ht' : treeTest p.1.2.1 a' Q = true) (E : pieceGroup p.1.1 P ≃* A)
    (E' : pieceGroup p.1.2 Q ≃* B) {χ : A →* Multiplicative (ZMod 2)}
    {χ' : B →* Multiplicative (ZMod 2)} (hπ : IsMirrorParity p.1.1 P (χ.comp E.toMonoidHom))
    (hπ' : IsMirrorParity p.1.2 Q (χ'.comp E'.toMonoidHom)) {φ ψ : A ≃* B}
    (hconj : ∀ r, χ r = Multiplicative.ofAdd 1 → r * r = 1 → IsConj (φ r) (ψ r))
    (hpair : ∀ r r' z z', χ r = Multiplicative.ofAdd 1 → r * r = 1 →
      χ' r' = Multiplicative.ofAdd 1 → r' * r' = 1 → φ r = z * r' * z⁻¹ →
      ψ r = z' * r' * z'⁻¹ →
      ∀ b b' : ↥(evenCentralizer χ r) →* ↥(evenCentralizer χ' r'),
        (∀ g, (b g : B) = z⁻¹ * φ g * z * parityFix χ' r' (z⁻¹ * φ g * z)) →
        (∀ g, (b' g : B) = z'⁻¹ * ψ g * z' * parityFix χ' r' (z'⁻¹ * ψ g * z')) →
        ∀ g, ↥(evenCentralizer χ r) ≃* PresentedGroup {Port.SurfaceWord.orientableWord g} →
        ∀ {T U : List (List ℕ)} {s : List Bool}, boundsTest T s U = true →
        ∀ {l : ℕ → ℕ → ↥(evenCentralizer χ r)}, IsLabelling U l →
        ∀ f₁ f₂ : ↥(evenCentralizer χ' r') →* Multiplicative ℤ,
          cupPairing T s U l (f₁.comp b') (f₂.comp b') = cupPairing T s U l (f₁.comp b) (f₂.comp b))
    (hψ : IsGoodMap p P Q (E'.symm.toMonoidHom.comp (ψ.toMonoidHom.comp E.toMonoidHom))) :
    IsGoodMap p P Q (E'.symm.toMonoidHom.comp (φ.toMonoidHom.comp E.toMonoidHom)) := by
  let mir : ℕ → pieceGroup p.1.1 P := (pieceList p.1.1 P).mirror
  let mir' : ℕ → pieceGroup p.1.2 Q := (pieceList p.1.2 Q).mirror
  have hmodd : ∀ v, SameMember p.1.1.sides v v →
      χ (E (mir v)) = Multiplicative.ofAdd 1 ∧ E (mir v) * E (mir v) = 1 := fun v hv =>
    ⟨hπ.map_mirrorVal hv,
      by rw [← map_mul, show mir v * mir v = 1 from mirrorVal_sq v hv.1, map_one]⟩
  have hconjP : ∀ v, SameMember (pieceList p.1.1 P).sideComplex v v →
      IsConj ((E'.symm.toMonoidHom.comp (φ.toMonoidHom.comp E.toMonoidHom))
          ((pieceList p.1.1 P).mirror v))
        ((E'.symm.toMonoidHom.comp (ψ.toMonoidHom.comp E.toMonoidHom))
          ((pieceList p.1.1 P).mirror v)) := fun v hv =>
    E'.symm.toMonoidHom.map_isConj (hconj _ (hmodd v hv).1 (hmodd v hv).2)
  refine ⟨hψ.1.of_isConj hconjP, MirrorHasSign.of_cupPairing (a := a) (a' := a') ht ht'
    (fun m hm => exists_superset_of_mem_sideList hm)
    (fun m hm => exists_superset_of_mem_sideList hm) hx.sides_shape (hπ.map_mirrorIncl ht)
    (hπ'.map_mirrorIncl ht') (fun w hw => hπ'.map_mirrorVal hw)
    (fun cc w l l' hcc hl hl' he => hy.walkSum_eq_of_walkElt_eq ht' hcc hl hl' he) hconjP ?_ hψ.2⟩
  intro v w (z : pieceGroup p.1.2 Q) (z₂ : pieceGroup p.1.2 Q) hv hw
    (hz : E'.symm (φ (E (mir v))) = z * mir' w * z⁻¹)
    (hz₂ : E'.symm (ψ (E (mir v))) = z₂ * mir' w * z₂⁻¹) b b₂ hb hb₂ l hl f₁ f₂
  obtain ⟨g, ⟨eC⟩⟩ := exists_evenCentralizer_equiv_surface hx ht hπ hv
  let θ : ↥(evenCentralizer (χ.comp E.toMonoidHom) (mir v)) ≃* ↥(evenCentralizer χ (E (mir v))) :=
    (E.subgroupMap _).trans (MulEquiv.subgroupCongr (map_evenCentralizer E χ _))
  let θ' : ↥(evenCentralizer (χ'.comp E'.toMonoidHom) (mir' w)) ≃*
      ↥(evenCentralizer χ' (E' (mir' w))) :=
    (E'.subgroupMap _).trans (MulEquiv.subgroupCongr (map_evenCentralizer E' χ' _))
  have hθ : ∀ k, (θ k : A) = E k := fun k => rfl
  have hθ' : ∀ k, (θ' k : B) = E' k := fun k => rfl
  have hθs : ∀ k, E (θ.symm k) = (k : A) := fun k => by rw [← hθ, θ.apply_symm_apply]
  have himage : ∀ {ξ : A ≃* B} {u : pieceGroup p.1.2 Q},
      E'.symm (ξ (E (mir v))) = u * mir' w * u⁻¹ →
      ξ (E (mir v)) = E' u * E' (mir' w) * (E' u)⁻¹ := fun {ξ u} h => by
    rw [← map_inv, ← map_mul, ← map_mul, ← h, MulEquiv.apply_symm_apply]
  have hval : ∀ {ξ : A ≃* B} {u : pieceGroup p.1.2 Q}
      {c : ↥(evenCentralizer (χ.comp E.toMonoidHom) (mir v)) →*
        ↥(evenCentralizer (χ'.comp E'.toMonoidHom) (mir' w))},
      (∀ k, (c k : pieceGroup p.1.2 Q) = u⁻¹ * E'.symm (ξ (E k)) * u *
        parityFix (χ'.comp E'.toMonoidHom) (mir' w) (u⁻¹ * E'.symm (ξ (E k)) * u)) →
      ∀ k, ((θ'.toMonoidHom.comp (c.comp θ.symm.toMonoidHom)) k : B) =
        (E' u)⁻¹ * ξ k * E' u * parityFix χ' (E' (mir' w)) ((E' u)⁻¹ * ξ k * E' u) := by
    intro ξ u c hc k
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_toMonoidHom, hθ', hc, map_mul, map_parityFix]
    simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, hθs]
  have hl' : IsLabelling (pieceList p.1.1 P).sides
      (l : ℕ → ℕ → ↥(evenCentralizer (χ.comp E.toMonoidHom) (mir v))) := hl
  have key := hpair (E (mir v)) (E' (mir' w)) (E' z) (E' z₂) (hmodd v hv).1 (hmodd v hv).2
    (hπ'.map_mirrorVal hw)
    (by rw [← map_mul, show mir' w * mir' w = 1 from mirrorVal_sq w hw.1, map_one])
    (himage hz) (himage hz₂) _ _ (hval hb) (hval hb₂) g (θ.symm.trans eC) hx.bounds
    (IsLabelling.map hl' θ.toMonoidHom) (f₁.comp θ'.symm.toMonoidHom)
    (f₂.comp θ'.symm.toMonoidHom)
  have hcancel : ∀ (c : ↥(evenCentralizer (χ.comp E.toMonoidHom) (mir v)) →*
      ↥(evenCentralizer (χ'.comp E'.toMonoidHom) (mir' w)))
      (f : ↥(evenCentralizer (χ'.comp E'.toMonoidHom) (mir' w)) →* Multiplicative ℤ),
      ((f.comp θ'.symm.toMonoidHom).comp (θ'.toMonoidHom.comp (c.comp θ.symm.toMonoidHom))).comp
        θ.toMonoidHom = f.comp c := fun c f => MonoidHom.ext fun k => by
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  have key' := ((cupPairing_comp θ.toMonoidHom _ _).trans key).trans
    (cupPairing_comp θ.toMonoidHom _ _).symm
  exact ((congrArg₂ _ (hcancel b f₁) (hcancel b f₂)).symm.trans key'.symm).trans
    (congrArg₂ _ (hcancel b₂ f₁) (hcancel b₂ f₂))

end LowDimensionalTopology.Refuter
