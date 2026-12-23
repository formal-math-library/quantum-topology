/-
1–4 moves at one tetrahedron.
-/
import Canon.Lemmas.SpineCalculus.Moves.Addition.Add

/-!
# 1–4 moves at one tetrahedron

Two 1–4 moves at the same tetrahedron, whatever the names of its vertices and of the centre, give
the same triangulation up to numbering.

## Main results

* `SpineCalculus.LinkedTriangulation.FlipSite.nonempty_carrying_centreSite`.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra QuantumHyperbolic SpineCalculus.Flip

namespace SpineCalculus

namespace Flip

/-- The flip of a single tetrahedron read backwards gives each of its vertices a quarter of the
weight of the centre. -/
theorem shift_single {v : Fin 5} {Q : Finset (Fin 5)} (hQ : Q = {v}) (h : Qᶜᶜ.Nonempty)
    (w : Fin 5 → ℝ) {i : Fin 5} (hi : i ≠ v) : shift h w i = w i + w v / 4 := by
  subst hQ
  have hl : least h w = w v := by
    obtain ⟨j, hj, he⟩ := ({v}ᶜᶜ : Finset (Fin 5)).exists_mem_eq_inf' h w
    obtain rfl : j = v := by simpa using hj
    exact he
  rw [shift, if_pos (by simpa using hi), hl]
  simp [card_compl]
  ring

/-- The names of two tetrahedra that miss one name each, carried to each other by the vertices. -/
def nameMap (v w : Fin 5) (π ρ : Perm (Fin 4)) (z : Fin 5) : Fin 5 :=
  if z = v then w else name w ρ (place v π z)

/-- The carried names are different. -/
theorem nameMap_injective (v w : Fin 5) (π ρ : Perm (Fin 4)) :
    Function.Injective (nameMap v w π ρ) := by
  intro y z h
  unfold nameMap at h
  split_ifs at h with hy hz hz
  · exact hy.trans hz.symm
  · exact absurd h.symm (name_ne _ _ _)
  · exact absurd h (name_ne _ _ _)
  · exact Patch.place_injOn hy hz (name_injective w ρ h)

end Flip

namespace LinkedTriangulation.FlipSite

variable {M : Type*} [TopologicalSpace M] [T2Space M] {X : LinkedTriangulation M}
  {Q : Finset (Fin 5)} (s : X.FlipSite Q) (ord : ↥Qᶜ → Perm (Fin 4))

/-- A 1–4 move at a tetrahedron is up to numbering that of its site with the centre named `0`. -/
theorem nonempty_carrying_centreSite (h : Q.card = 1) (p : ↥Q) (π : Perm (Fin 4))
    (ord' : ↥centreNameᶜ → Perm (Fin 4)) :
    Nonempty (Carrying (Homeomorph.refl M) (s.flip ord)
      ((X.centreSite (s.tet p) π).flip ord')) := by
  obtain ⟨v, hp⟩ := p
  have hQ : Q = {v} := by
    obtain ⟨w, rfl⟩ := card_eq_one.1 h
    rw [mem_singleton.1 hp]
  set τ := nameMap v 0 (s.order ⟨v, hp⟩) π with hτdef
  have hτ : Function.Injective τ := nameMap_injective _ _ _ _
  have hτv : τ v = 0 := if_pos rfl
  have hmem : ∀ q : ↥Qᶜ, τ q ∈ centreNameᶜ := fun q => mem_compl.2 fun hm =>
    mem_compl.1 q.2 (hτ ((mem_singleton.1 hm).trans hτv.symm) ▸ hp)
  have hrange : ∀ u, u ∈ Set.range s.tet ↔
      u ∈ Set.range (X.centreSite (s.tet ⟨v, hp⟩) π).tet := fun u =>
    ⟨fun ⟨q, hq⟩ => ⟨centrePole, by
        rw [← hq, show q = ⟨v, hp⟩ from Subtype.ext
          (mem_singleton.1 (hQ ▸ q.2 : (q : Fin 5) ∈ ({v} : Finset (Fin 5))))]⟩,
      fun ⟨_, hq⟩ => ⟨⟨v, hp⟩, hq⟩⟩
  let e₀ : s.toPatch.NewTet → (X.centreSite (s.tet ⟨v, hp⟩) π).toPatch.NewTet :=
    Sum.map (fun u => ⟨u.1, fun hu => u.2 ((hrange _).2 hu)⟩) fun q => ⟨τ q, hmem q⟩
  have he : Function.Bijective e₀ := by
    refine ⟨?_, ?_⟩
    · refine Function.Injective.sumMap (fun a b h => Subtype.ext ?_) fun a b h => Subtype.ext ?_
      · exact (Subtype.ext_iff.1 h :)
      · exact hτ (Subtype.ext_iff.1 h :)
    · rintro (u | q)
      · exact ⟨.inl ⟨u.1, fun hu => u.2 ((hrange _).1 hu)⟩, rfl⟩
      · obtain ⟨z, hz⟩ := (Finite.injective_iff_surjective.1 hτ) q
        refine ⟨.inr ⟨z, mem_compl.2 fun hm => mem_compl.1 q.2 ?_⟩,
          congrArg Sum.inr (Subtype.ext hz)⟩
        rw [mem_singleton, ← hz, ← hτv]
        exact congrArg τ (mem_singleton.1 (by simpa [hQ] using hm))
  have hσ : ∀ q : ↥Qᶜ, ∃ σ : Perm (Fin 4), ∀ i,
      name (τ q) (ord' ⟨τ q, hmem q⟩) (σ i) = τ (name q (ord q) i) := by
    intro q
    have hne : ∀ i, τ (name q (ord q) i) ≠ τ q := fun i => hτ.ne (name_ne _ _ _)
    have hinj : Function.Injective fun i =>
        place (τ q) (ord' ⟨τ q, hmem q⟩) (τ (name q (ord q) i)) := fun i j hij =>
      name_injective _ _ (hτ (Patch.place_injOn (hne i) (hne j) hij))
    exact ⟨Equiv.ofBijective _ ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩,
      fun i => name_place _ (hne i)⟩
  choose σ hσ using hσ
  refine ⟨Carrying.ofImageCarrier (Equiv.ofBijective e₀ he) (Sum.elim (fun _ => 1) σ) ?_
    (by simp only [FlipSite.carrier_flip, Homeomorph.refl_apply, Set.image_id', id_eq])⟩
  rintro (u | q) x
  · rfl
  -- the two readings of a point of a new tetrahedron
  set w := weight q (ord q) x
  set w' := weight (τ q) (ord' ⟨τ q, hmem q⟩) (renamePoint (σ q) x) with hw'
  have hw : ∀ z, w' (τ z) = w z := by
    intro z
    obtain rfl | hz := eq_or_ne z (q : Fin 5)
    · rw [hw', weight_self]
      exact (weight_self _ _ _).symm
    · obtain ⟨i, rfl⟩ : ∃ i, name q (ord q) i = z := ⟨_, name_place _ hz⟩
      rw [hw', ← hσ, weight_name]
      exact (congrArg x.1 ((σ q).symm_apply_apply i)).trans (weight_name _ _ _ _).symm
  have hzero : ∀ (u : FlipPoint Q), u.1 v = 0 := fun u => by
    obtain ⟨p, hp', h'⟩ := u.2.2
    rwa [mem_singleton.1 (by simpa [hQ] using hp' : p ∈ ({v} : Finset (Fin 5)))] at h'
  have hzero' : ∀ (u : FlipPoint centreName), u.1 0 = 0 := fun u => by
    obtain ⟨p, hp', h'⟩ := u.2.2
    rwa [mem_singleton.1 hp'] at h'
  show s.toPatch.flipMap ord X.quasiRegular.1 s.nonempty (.inr q) x =
    (X.centreSite (s.tet ⟨v, hp⟩) π).toPatch.flipMap ord' X.quasiRegular.1
      (X.centreSite (s.tet ⟨v, hp⟩) π).nonempty (.inr ⟨τ q, hmem q⟩) (renamePoint (σ q) x)
  refine (landing_eq (s.toPatch.agree_point X.quasiRegular.1) _ ⟨v, hp⟩ (hzero _)).trans
    (Eq.trans ?_ (landing_eq
      ((X.centreSite (s.tet ⟨v, hp⟩) π).toPatch.agree_point X.quasiRegular.1) _
      centrePole (hzero' _)).symm)
  refine congrArg (point X.tri X.quasiRegular.1 (s.tet ⟨v, hp⟩)) (Subtype.ext (funext fun c => ?_))
  show shift (P := Qᶜ) _ w (name v (s.order ⟨v, hp⟩) c) =
    shift (P := centreNameᶜ) _ w' (name 0 π c)
  rw [shift_single hQ _ _ (name_ne _ _ _), shift_single (v := 0) rfl _ _ (name_ne _ _ _),
    ← hw, ← hw v, hτv]
  congr 2
  rw [hτdef, nameMap, if_neg (name_ne _ _ _), place_name]

end LinkedTriangulation.FlipSite

end SpineCalculus

end
